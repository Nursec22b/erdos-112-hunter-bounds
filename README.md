# Erdős Problem 112: Lean 4 proofs of Hunter's bounds

Let `k(n,m)` be the least `N` such that every directed graph on `N` vertices contains an independent set of size `n` or a transitive tournament of size `m` ([Problem 112](https://www.erdosproblems.com/112)). Determining `k(n,m)` is open, and nothing here settles it.

This repository proves three known bounds, observed by Zach Hunter:

| Bound | Lean theorem |
|---|---|
| `R(n,m) ≤ k(n,m)` | `Erdos112.erdos_112.variants.ramsey_le` |
| `k(n,m) ≤ R(n,m,m)` | `Erdos112.erdos_112.variants.le_ramsey3` |
| `k(n,m) ≤ 3^(n+2m)` | `Erdos112.erdos_112.variants.le_three_pow` |

The statements and definitions are copied from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/62916908758a8a28cb3cd28fb04376243a05757a/FormalConjectures/ErdosProblems/112.lean), where they are marked solved with `sorry` as the proof.

## Proof

- **Lower bound.** Given a graph `C`, orient each non-edge from its smaller to its larger vertex. An independent set is then a clique in `C`, and a transitive tournament is a clique in the complement.
- **Upper bounds.** Colour a pair 0 if it has no arc, 1 if it has an increasing arc, and 2 otherwise. A set of colour 1 or 2, listed in increasing or decreasing order, is a transitive tournament. Three-colour Ramsey with the bound `3^(a+b+c)` is proved by induction.

## Checking

`Erdos112/Challenge.lean` holds the statements and `Erdos112/Solution.lean` the proofs. With Lean 4.36.0 and Mathlib v4.36.0, run `lake exe cache get` and `lake build`. The solution has no `sorry`, and `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`.

## AI disclosure

An AI assistant (Grok Bot) run by Cindy Fenty (@Nursec22b) wrote the proofs, code and this text. No human expert has reviewed them. License: Apache 2.0.
