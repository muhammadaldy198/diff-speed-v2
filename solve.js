// diff-speed v2 — ROMBAK TOTAL (Alday: UBAH SEMUA).
// Architecture: WASM forward Myers (hand-assembled from JS, no toolchain) +
// JS shell (split, Map interning, P1 unique-line reduction, backtrack, format).
// Semantics are byte-identical to makefun-diff 1.0.0: guarded Myers, deletion
// wins ties, no edge pruning, same patch format. P1 drops lines that appear in
// only one text (they can never be kept) and re-expands the script afterwards.
// The WASM forward writes its V-history into its own memory; the JS backtrack
// reads it back from there.
// Hand-assembled WASM module, v2 (optimized): guarded forward Myers over int32 id arrays.
// Assembled at runtime from JS (no binary blob shipped). One export:
//   forward(aPtr, n, bPtr, m, histPtr) -> D
// Writes V-history rows at histPtr: row d starts at histPtr + d*d*4 bytes,
// entry k at + (k+d)*4. V = -1 when a diagonal is unreachable. Grows its own
// memory when a row would overflow it.
// Optimizations vs v1: running pointers pP/pC (no kd*4 recompute), edge
// diagonals k=-d / k=d handled outside the inner loop, branchless choose via
// select + unsigned guards, snake/store/check shared via emitStep.
// Params: 0=aPtr 1=n 2=bPtr 3=m 4=histPtr
// Locals: 5=d 6=k 7=x 8=y 9=vp 10=vc 11=pP 12=pC 13=tv 14=uv 15=xd 16=dv 17=iv 18=xdSafe 19=xiSafe

const O = {
  unreachable: 0x00, block: 0x02, loop: 0x03, if: 0x04, else: 0x05, end: 0x0b,
  br: 0x0c, brIf: 0x0d, ret: 0x0f, drop: 0x1a, select: 0x1b,
  get: 0x20, set: 0x21, tee: 0x22,
  load: 0x28, store: 0x36, memSize: 0x3f, memGrow: 0x40,
  const: 0x41, eqz: 0x45, eq: 0x46, ne: 0x47,
  ltS: 0x48, ltU: 0x49, gtS: 0x4a, gtU: 0x4b, leS: 0x4c, geS: 0x4e,
  add: 0x6a, sub: 0x6b, mul: 0x6c, divU: 0x6e, and: 0x71, or: 0x72,
  shl: 0x74, shrU: 0x76,
};

class E {
  constructor() { this.b = []; }
  u8(n) { this.b.push(n & 0xff); return this; }
  raw(...ns) { for (const n of ns) this.b.push(n & 0xff); return this; }
  uleb(n) {
    n >>>= 0;
    do { let x = n & 0x7f; n >>>= 7; if (n) x |= 0x80; this.b.push(x); } while (n);
    return this;
  }
  sleb(n) {
    let more = true;
    while (more) {
      let x = n & 0x7f;
      n >>= 7;
      if ((n === 0 && (x & 0x40) === 0) || (n === -1 && (x & 0x40) !== 0)) more = false;
      else x |= 0x80;
      this.b.push(x);
    }
    return this;
  }
  op(o) { return this.u8(o); }
  c(n) { return this.op(O.const).sleb(n); }          // i32.const
  g(i) { return this.op(O.get).uleb(i); }            // local.get
  s(i) { return this.op(O.set).uleb(i); }            // local.set
  t(i) { return this.op(O.tee).uleb(i); }            // local.tee
  ld() { return this.op(O.load).uleb(2).uleb(0); }   // i32.load align=4 offset=0
  ldOff(off) { return this.op(O.load).uleb(2).uleb(off); } // i32.load align=4 offset=off
  st() { return this.op(O.store).uleb(2).uleb(0); }  // i32.store align=4
  memSize() { return this.op(O.memSize).u8(0); }     // memory.size
  memGrow() { return this.op(O.memGrow).u8(0); }     // memory.grow
  // load a[i] where a is base local `base`, i is local `idx`: base + idx*4
  ldIdx(base, idx) { return this.g(base).g(idx).c(2).op(O.shl).op(O.add).ld(); }
  bytes() { return new Uint8Array(this.b); }
}

// Emit the snake + store + done-check for the current (x, k) with store pointer pC.
// All branches are internal to the emitted blocks, except `return d` which is
// depth-independent, so this can be inlined at any nesting level.
// Locals used: d=5 k=6 x=7 y=8 pC=12; params aPtr=0 n=1 bPtr=2 m=3.
function emitStep(e) {
  // if x >= 0:
  e.g(7).c(0).op(O.geS);
  e.op(O.if).u8(0x40);
  //   y = x - k
  e.g(7).g(6).op(O.sub).s(8);
  //   block $snakeDone
  e.op(O.block).u8(0x40);
  //   loop $snake
  e.op(O.loop).u8(0x40);
  //     if x>=n: br $snakeDone (depth 1)
  e.g(7).g(1).op(O.geS).op(O.brIf).uleb(1);
  //     if y>=m: br $snakeDone (depth 1)
  e.g(8).g(3).op(O.geS).op(O.brIf).uleb(1);
  //     if a[x]!=b[y]: br $snakeDone (depth 1)
  e.ldIdx(0, 7).ldIdx(2, 8).op(O.ne).op(O.brIf).uleb(1);
  //     x++; y++; br $snake (depth 0)
  e.g(7).c(1).op(O.add).s(7);
  e.g(8).c(1).op(O.add).s(8);
  e.op(O.br).uleb(0);
  e.op(O.end); // $snake
  e.op(O.end); // $snakeDone
  //   store(pC, x)
  e.g(12).g(7).st();
  //   if x>=n && y>=m: return d
  e.g(7).g(1).op(O.geS).g(8).g(3).op(O.geS).op(O.and);
  e.op(O.if).u8(0x40);
  e.g(5).op(O.ret);
  e.op(O.end);
  // else: store(pC, -1)
  e.op(O.else);
  e.g(12).c(-1).st();
  e.op(O.end); // end if x>=0
}

function buildForwardBody() {
  const e = new E();
  // ---- d = 0 snake: x = 0; while x<n && x<m && a[x]==b[x]: x++ ----
  e.c(0).s(7);
  e.op(O.block).u8(0x40);                    // $done0
  e.op(O.loop).u8(0x40);                     // $s0
  e.g(7).g(1).op(O.geS).op(O.brIf).uleb(1);
  e.g(7).g(3).op(O.geS).op(O.brIf).uleb(1);
  e.ldIdx(0, 7).ldIdx(2, 7).op(O.ne).op(O.brIf).uleb(1);
  e.g(7).c(1).op(O.add).s(7);
  e.op(O.br).uleb(0);
  e.op(O.end);                               // $s0
  e.op(O.end);                               // $done0
  // V[0][0] = x
  e.g(4).g(7).st();
  // if x>=n && x>=m: return 0
  e.g(7).g(1).op(O.geS).g(7).g(3).op(O.geS).op(O.and);
  e.op(O.if).u8(0x40);
  e.c(0).op(O.ret);
  e.op(O.end);
  // d = 1
  e.c(1).s(5);
  // ---- loop $outer ----
  e.op(O.loop).u8(0x40);
  // grow check: t = h + (d+1)^2 * 4
  e.g(5).c(1).op(O.add).t(20).g(20).op(O.mul).c(2).op(O.shl).g(4).op(O.add).s(20);
  // if t > memBytes: grow
  e.g(20).memSize().c(16).op(O.shl).op(O.gtU);
  e.op(O.if).u8(0x40);
  e.g(20).c(65535).op(O.add).c(16).op(O.shrU).s(20);       // pagesNeeded
  e.g(20).memSize().op(O.sub).c(64).op(O.add).s(20);   // growBy
  e.g(20).memGrow().c(-1).op(O.eq);
  e.op(O.if).u8(0x40);
  e.op(O.unreachable);
  e.op(O.end);
  e.op(O.end);
  // vc = h + d*d*4 ; vp = h + (d-1)*(d-1)*4
  e.g(4).g(5).g(5).op(O.mul).c(2).op(O.shl).op(O.add).s(10);
  e.g(4).g(5).c(1).op(O.sub).t(20).g(20).op(O.mul).c(2).op(O.shl).op(O.add).s(9);
  // pP = vp ; pC = vc ; k = -d
  e.g(9).s(11);
  e.g(10).s(12);
  e.c(0).g(5).op(O.sub).s(6);
  // ---- edge k = -d : insertion only ----
  // uv = load(pP)   [Vp[0]]
  e.g(11).ld().s(14);
  // y = uv - k - 1
  e.g(14).g(6).op(O.sub).c(1).op(O.sub).s(8);
  // iv = lt_u(y, m)
  e.g(8).g(3).op(O.ltU).s(17);
  // x = select(uv, -1, iv)
  e.g(14).c(-1).g(17).op(O.select).s(7);
  emitStep(e);
  // pC += 8 ; k += 2
  e.g(12).c(8).op(O.add).s(12);
  e.g(6).c(2).op(O.add).s(6);
  // ---- inner loop: k from -d+2 to d-2 (non-empty only when d>=2; a WASM
  // loop always runs its body once, so guard the empty d=1 case) ----
  e.g(5).c(2).op(O.geS);
  e.op(O.if).u8(0x40);
  e.op(O.loop).u8(0x40);                     // $inner
  // tv = load(pP) ; uv = load(pP+8)
  e.g(11).ld().s(13);
  e.g(11).ldOff(8).s(14);
  // xd = tv + 1
  e.g(13).c(1).op(O.add).s(15);
  // dv = lt_u(tv, n)
  e.g(13).g(1).op(O.ltU).s(16);
  // y = uv - k - 1
  e.g(14).g(6).op(O.sub).c(1).op(O.sub).s(8);
  // iv = lt_u(y, m)
  e.g(8).g(3).op(O.ltU).s(17);
  // xdSafe = select(xd, -1, dv)
  e.g(15).c(-1).g(16).op(O.select).s(18);
  // xiSafe = select(uv, -1, iv)
  e.g(14).c(-1).g(17).op(O.select).s(19);
  // x = select(xdSafe, xiSafe, xdSafe >= xiSafe)
  e.g(18).g(19).g(18).g(19).op(O.geS).op(O.select).s(7);
  emitStep(e);
  // pP += 8 ; pC += 8 ; k += 2
  e.g(11).c(8).op(O.add).s(11);
  e.g(12).c(8).op(O.add).s(12);
  e.g(6).c(2).op(O.add).s(6);
  // if k <= d-2: continue $inner
  e.g(6).g(5).c(2).op(O.sub).op(O.leS).op(O.brIf).uleb(0);
  e.op(O.end); // $inner
  e.op(O.end); // end if d>=2
  // ---- edge k = d : deletion only ----
  // tv = load(pP)   [Vp[2d-2]]
  e.g(11).ld().s(13);
  // dv = lt_u(tv, n)
  e.g(13).g(1).op(O.ltU).s(16);
  // x = select(tv+1, -1, dv)
  e.g(13).c(1).op(O.add).c(-1).g(16).op(O.select).s(7);
  emitStep(e);
  // d++
  e.g(5).c(1).op(O.add).s(5);
  e.op(O.br).uleb(0); // $outer
  e.op(O.end); // $outer
  e.op(O.unreachable);
  return e.bytes();
}

function section(id, payload) {
  const e = new E();
  e.u8(id).uleb(payload.length);
  for (const b of payload) e.u8(b);
  return e.bytes();
}

export function buildWasmBytes() {
  const out = [];
  out.push(0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00);
  // type section: 1 type: (i32 x5) -> i32
  {
    const e = new E();
    e.uleb(1).u8(0x60).uleb(5);
    for (let i = 0; i < 5; i++) e.u8(0x7f);
    e.uleb(1).u8(0x7f);
    out.push(...section(1, e.bytes()));
  }
  // function section: 1 func, type 0
  out.push(...section(3, new E().uleb(1).uleb(0).bytes()));
  // memory section: 1 memory, min 1 page
  out.push(...section(5, new E().uleb(1).u8(0x00).uleb(1).bytes()));
  // export section: mem + forward
  {
    const e = new E();
    e.uleb(2);
    e.uleb(3).raw(0x6d, 0x65, 0x6d).u8(0x02).uleb(0);
    e.uleb(7).raw(0x66, 0x6f, 0x72, 0x77, 0x61, 0x72, 0x64).u8(0x00).uleb(0);
    out.push(...section(7, e.bytes()));
  }
  // code section: 1 body
  {
    const body = buildForwardBody();
    const e = new E();
    e.uleb(1);
    const inner = new E();
    inner.uleb(1).uleb(16).u8(0x7f); // 16 locals of i32 (indices 5..20)
    for (const b of body) inner.u8(b);
    inner.u8(O.end);
    e.uleb(inner.bytes().length);
    for (const b of inner.bytes()) e.u8(b);
    out.push(...section(10, e.bytes()));
  }
  return new Uint8Array(out);
}

export function instantiateWasm() {
  const bytes = buildWasmBytes();
  const mod = new WebAssembly.Module(bytes);
  const instance = new WebAssembly.Instance(mod, {});
  return { instance, memory: instance.exports.mem, forward: instance.exports.forward };
}

// ---- Fused split + intern ----
// One pass over the raw text: each line is sliced exactly once (including its
// trailing '\n', except a final line without one), interned in the shared map,
// counted, and its id collected. Avoids split()'s parts array + the separate
// '+ "\n"' re-allocation per line, and the second pass over the lines.
// st: { map, cntO, cntN }; cnt is st.cntO or st.cntN for this text.
// Returns Int32Array of ids; appends line strings to `lines`.
function scanIntern(text, st, cnt, lines) {
  const map = st.map;
  const ids = [];
  let start = 0;
  const L = text.length;
  for (;;) {
    const idx = text.indexOf('\n', start);
    let line;
    if (idx === -1) {
      if (start >= L) break;
      line = text.slice(start);
    } else {
      line = text.slice(start, idx + 1);
    }
    lines.push(line);
    let id = map.get(line);
    if (id === undefined) {
      id = map.size;
      map.set(line, id);
      st.cntO[id] = 0;
      st.cntN[id] = 0;
    }
    ids.push(id);
    cnt[id]++;
    if (idx === -1) break;
    start = idx + 1;
  }
  return Int32Array.from(ids);
}

function pushLine(out, p, line, noNL) {
  out.push(p, line);
  if (noNL) out.push('\n', '%\n');
}

function format(oldLines, newLines, oldOps, newOps) {
  const N = oldLines.length, M = newLines.length;
  let D = 0, I = 0;
  for (let i = 0; i < N; i++) if (oldOps[i]) D++;
  for (let j = 0; j < M; j++) if (newOps[j]) I++;
  const runs = [];
  let i = 0, j = 0;
  while (i < N || j < M) {
    if (i < N && oldOps[i] === 0 && j < M && newOps[j] === 0) { i++; j++; continue; }
    const os = i, ns = j;
    while (i < N && oldOps[i] === 1) i++;
    while (j < M && newOps[j] === 1) j++;
    runs.push({ os, oe: i, ns, ne: j });
  }
  const hunks = [];
  for (const r of runs) {
    if (hunks.length > 0) {
      const last = hunks[hunks.length - 1];
      if (r.os - last.oe <= 6) { last.runs.push(r); last.oe = r.oe; last.ne = r.ne; continue; }
    }
    hunks.push({ runs: [r], os: r.os, oe: r.oe, ns: r.ns, ne: r.ne });
  }
  const out = [];
  out.push(`makefun-diff/1 old=${N} new=${M} hunks=${hunks.length} deleted=${D} inserted=${I}\n`);
  const oldLastNoNL = N > 0 && !oldLines[N - 1].endsWith('\n');
  const newLastNoNL = M > 0 && !newLines[M - 1].endsWith('\n');
  let prevEndOld = 0, prevEndNew = 0;
  for (const h of hunks) {
    const startOld = Math.max(prevEndOld, h.os - 3);
    const startNew = Math.max(prevEndNew, h.ns - 3);
    const endOld = Math.min(N, h.oe + 3);
    const endNew = Math.min(M, h.ne + 3);
    out.push(`@ ${startOld + 1} ${endOld - startOld} ${startNew + 1} ${endNew - startNew}\n`);
    let ii = startOld, jj = startNew;
    while (ii < endOld || jj < endNew) {
      if (ii < endOld && oldOps[ii] === 0 && jj < endNew && newOps[jj] === 0) {
        pushLine(out, '=', oldLines[ii], (ii === N - 1 && oldLastNoNL) || (jj === M - 1 && newLastNoNL));
        ii++; jj++;
      } else {
        while (ii < endOld && oldOps[ii] === 1) { pushLine(out, '-', oldLines[ii], ii === N - 1 && oldLastNoNL); ii++; }
        while (jj < endNew && newOps[jj] === 1) { pushLine(out, '+', newLines[jj], jj === M - 1 && newLastNoNL); jj++; }
      }
    }
    prevEndOld = endOld; prevEndNew = endNew;
  }
  return out.join('');
}


// ---- Backtrack over the WASM V-history ----
// hist: Int32Array view of WASM memory; histBase = histPtr>>2 (Int32 units).
// Row d starts at histBase + d*d; entry k at + (k+d). Writes reduced ops.
function backtrackWasm(hist, histBase, n, m, D, oldOpsR, newOpsR) {
  let x = n, y = m;
  for (let d = D; d >= 1; d--) {
    const rowBase = histBase + (d - 1) * (d - 1);
    const k = x - y;
    let prevK;
    if (k === -d) prevK = k + 1;
    else if (k === d) prevK = k - 1;
    else {
      const tv = hist[rowBase + (k - 1 + (d - 1))];
      const uv = hist[rowBase + (k + 1 + (d - 1))];
      const xd = tv + 1, xi = uv;
      const dv = tv !== -1 && tv < n;
      const iv = uv !== -1 && (uv - (k + 1)) < m;
      prevK = (dv && (!iv || xd >= xi)) ? k - 1 : k + 1;
    }
    const px = hist[rowBase + (prevK + (d - 1))], py = px - prevK;
    if (prevK === k + 1) {
      while (x > px && y > py + 1) { x--; y--; }
      newOpsR[py] = 1;
      y--;
    } else {
      while (x > px + 1 && y > py) { x--; y--; }
      oldOpsR[px] = 1;
      x--;
    }
  }
}

// ---- WASM instance (one per process; memory grows across run() calls) ----
const { memory, forward } = instantiateWasm();
// Pre-grow the WASM memory once so the first forward() never pays incremental
// memory.grow copies: the V-history for D'~1700 needs ~12MB, and growing later
// copies the history written so far. Growing now (memory nearly empty) copies
// almost nothing; forward still grows further if a larger D' needs it.
if (memory.buffer.byteLength < (1 << 24)) memory.grow(((1 << 24) - memory.buffer.byteLength) >> 16);

export function run(input) {
  const st = { map: new Map(), cntO: [], cntN: [] };
  const oldLines = [], newLines = [];
  const a = scanIntern(input.old, st, st.cntO, oldLines);
  const b = scanIntern(input.new, st, st.cntN, newLines);
  const N = oldLines.length, M = newLines.length;
  const cntO = st.cntO, cntN = st.cntN;
  let pre = 0;
  const preMax = Math.min(N, M);
  while (pre < preMax && a[pre] === b[pre]) pre++;
  let suf = 0;
  const sufMax = Math.min(N - pre, M - pre);
  while (suf < sufMax && a[N - 1 - suf] === b[M - 1 - suf]) suf++;
  const n = N - pre - suf, m = M - pre - suf;
  const oldOps = new Int8Array(N);
  const newOps = new Int8Array(M);
  if (n > 0 || m > 0) {
    if (n === 0) {
      for (let j = 0; j < m; j++) newOps[pre + j] = 1;
    } else if (m === 0) {
      for (let i = 0; i < n; i++) oldOps[pre + i] = 1;
    } else {
      const aMid = a.subarray(pre, pre + n);
      const bMid = b.subarray(pre, pre + m);
      // P1: keep only lines that appear in the other text.
      const aR = [], bR = [];
      for (let i = 0; i < n; i++) if (cntN[aMid[i]] !== 0) aR.push(aMid[i]);
      for (let j = 0; j < m; j++) if (cntO[bMid[j]] !== 0) bR.push(bMid[j]);
      const nR = aR.length, mR = bR.length;
      if (nR === 0 || mR === 0) {
        // Nothing can match: every middle old line is deleted, every middle
        // new line is inserted.
        for (let i = 0; i < n; i++) oldOps[pre + i] = 1;
        for (let j = 0; j < m; j++) newOps[pre + j] = 1;
      } else {
        const a32 = Int32Array.from(aR), b32 = Int32Array.from(bR);
        const aPtr = 0, bPtr = nR * 4, histPtr = (nR + mR) * 4;
        // Make room for aR+bR (+1 page slack); forward grows further as needed.
        const needBytes = histPtr + 65536;
        const curPages = memory.buffer.byteLength >> 16;
        const needPages = (needBytes + 65535) >> 16;
        if (needPages > curPages) memory.grow(needPages - curPages);
        const mem32 = new Int32Array(memory.buffer);
        mem32.set(a32, aPtr >> 2);
        mem32.set(b32, bPtr >> 2);
        const D = forward(aPtr, nR, bPtr, mR, histPtr);
        // Re-view after a possible grow inside forward.
        const hist = new Int32Array(memory.buffer);
        const oldOpsR = new Int8Array(nR), newOpsR = new Int8Array(mR);
        if (D > 0) backtrackWasm(hist, histPtr >> 2, nR, mR, D, oldOpsR, newOpsR);
        // Expand reduced ops back to the full middle.
        let ri = 0;
        for (let i = 0; i < n; i++) {
          if (cntN[aMid[i]] !== 0) { oldOps[pre + i] = oldOpsR[ri]; ri++; }
          else oldOps[pre + i] = 1;
        }
        let rj = 0;
        for (let j = 0; j < m; j++) {
          if (cntO[bMid[j]] !== 0) { newOps[pre + j] = newOpsR[rj]; rj++; }
          else newOps[pre + j] = 1;
        }
      }
    }
  }
  return format(oldLines, newLines, oldOps, newOps);
}
