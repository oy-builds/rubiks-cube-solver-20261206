[![make.fun · rubiks-cube-solver-01-run-20261206](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/oy-builds/rubiks-cube-solver-20261206/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/oy-builds/rubiks-cube-solver-20261206/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)

# Rubik's Cube Solver

An original two-phase Rubik's Cube solver in a single TypeScript file
(`main.ts`, Node 22, no dependencies). It reads each scrambled cube from
`/input/<id>/cube.txt` (54-letter Kociemba facelet string) and writes a
move string to `/output/<id>/solution.txt`.

## Approach

Herbert Kociemba's two-phase algorithm, reimplemented from the published
description of the method:

- **Phase 1** drives the cube into the subgroup `H = <U, D, R2, F2, L2, B2>`
  (every edge and corner oriented, the four slice edges inside the middle
  slice), searched by increasing phase-1 depth and pruned by two pattern
  tables (slice x twist, slice x flip).
- **Phase 2** finishes inside `H` by iterative deepening, pruned by two
  more tables (slice-permutation x corner-permutation x parity,
  slice-permutation x edge-permutation x parity).

All coordinates, move tables and pruning tables are built at runtime from
the cube geometry (nothing is shipped as a lookup blob), so the repository
stays small. The search is driven by a deterministic node budget, never
the wall clock, so two runs write byte-identical output. Each cube first
gets a fast fallback solution (at most 22 moves), then one improvement
round that re-searches with a lower length bound until the node budget
for the set is spent.

## Benchmark (kit practice set, 10 cubes)

| | Score (of 1,000,000) | Avg. solution length |
|---|---|---|
| This solver | **667,388** | 19.7 moves |
| House baseline (two-phase 1.0.0) | 585,405 | 21.7 moves |

Per-cube lengths on the practice set: 20, 20, 20, 20, 19, 20, 21, 18, 19,
20. Runtime on the practice set is about 15 seconds for all 10 cubes,
inside the 60-second wall budget; two runs produce byte-identical output.

## Run

```sh
node main.ts
```

`MAKEFUN_INPUT_DIR` and `MAKEFUN_OUTPUT_DIR` override `/input` and
`/output`, as the kit's starter does.
