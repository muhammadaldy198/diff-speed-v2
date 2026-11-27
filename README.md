# diff-speed v2

[![make.fun](https://make.fun/badge/diff-speed-01-run-20261126.svg)](https://make.fun/bounty/diff-speed-01-run-20261126)
[![rank](https://make.fun/badge/diff-speed-01-run-20261126/muhammadaldy198/diff-speed-v2/rank.svg)](https://make.fun/bounty/diff-speed-01-run-20261126)
[![reward](https://make.fun/badge/diff-speed-01-run-20261126/muhammadaldy198/diff-speed-v2/reward.svg)](https://make.fun/bounty/diff-speed-01-run-20261126)

A fast, exact line diff for the [diff-speed bounty](https://make.fun/bounty/diff-speed-01-run-20261126) on make.fun. Output is byte-identical to makefun-diff 1.0.0.

## Approach (total rebuild, v2)

- **Hand-assembled WASM forward Myers** (built from JS at runtime, no clang/emcc/rust): running pointers, edge diagonals handled outside the inner loop, branchless `select` choose with unsigned guards. The V-history lives in WASM memory.
- **P1 unique-line reduction**: lines appearing in only one text can never be kept, so they are dropped before Myers (D ~3800 → ~1700) and re-expanded into the script afterwards.
- **Fused split + intern**: one pass over the raw text slices each line exactly once and interns it in a shared Map.
- **JS backtrack** over the WASM V-history, then the standard patch formatter.

## Usage

The driver `main.ts` (from the make.fun kit) reads `/input/cases.json`, calls `run(input)` from `solve.js` per case, and writes `/output/answers.json`. Run with Node 22:

```
node main.ts
```

## Correctness

Validated against the makefun-diff 1.0.0 oracle: practice cases 4/4, hand edge cases 17/17, fuzz 30,000/30,000 with zero mismatches. Deterministic: byte-identical output across repeated runs.
