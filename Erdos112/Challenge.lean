/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Cindy Fenty.
Released under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

AI disclosure: the proofs and Lean code were produced by an AI assistant (Grok Bot) run by
Cindy Fenty (GitHub: Nursec22b).
-/
module

public import Mathlib

@[expose] public section

/-! # Erdős Problem 112: Hunter's bounds R(n,m) ≤ k(n,m) ≤ R(n,m,m) and k(n,m) ≤ 3^(n+2m)

The definitions and the three statements are copied from google-deepmind/formal-conjectures (commit
62916908758a8a28cb3cd28fb04376243a05757a), FormalConjectures/ErdosProblems/112.lean and
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean, without the category
attributes. The bounds are observations of Zach Hunter, see https://www.erdosproblems.com/112. -/

namespace SimpleGraph

/-- The two-colour graph Ramsey number: the least number of vertices such that every graph on them
contains the first graph or has a complement containing the second. -/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- The classical two-colour Ramsey number of two complete graphs. -/
noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

end SimpleGraph

namespace Erdos112

variable {V : Type*}

/-- `s` is independent in the underlying simple graph that records an edge whenever
either orientation is present in `G`. -/
def IsIndep (G : Digraph V) (s : Finset V) : Prop :=
  G.toSimpleGraphInclusive.IsIndepSet (s : Set V)

/-- The list `l` spans a transitive tournament in `G`: its vertices are distinct and every
earlier vertex has an arc to every later vertex. The tournament need not be induced. -/
def IsTransTournament (G : Digraph V) (l : List V) : Prop :=
  l.Nodup ∧ l.Pairwise G.Adj

/-- Every directed graph on `N` vertices contains an independent set of size `n` or a
transitive tournament of size `m`. -/
def ErdosRadoProperty (n m N : ℕ) : Prop :=
  ∀ G : Digraph (Fin N),
    (∃ s : Finset (Fin N), s.card = n ∧ IsIndep G s) ∨
    (∃ l : List (Fin N), l.length = m ∧ IsTransTournament G l)

/-- $k(n,m)$: the least $N$ such that every directed graph on $N$ vertices contains an
independent set of size $n$ or a transitive tournament of size $m$. -/
noncomputable def dirRamsey (n m : ℕ) : ℕ := sInf {N | ErdosRadoProperty n m N}

/-- `s` is monochromatic of colour `i` for the edge colouring `col`. -/
def IsMono (col : Sym2 V → Fin 3) (i : Fin 3) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → col s(x, y) = i

/-- The three-colour Ramsey number $R(a,b,c)$. -/
noncomputable def ramsey3 (a b c : ℕ) : ℕ :=
  sInf {N | ∀ col : Sym2 (Fin N) → Fin 3, ∃ s : Finset (Fin N),
    (s.card = a ∧ IsMono col 0 s) ∨ (s.card = b ∧ IsMono col 1 s) ∨
      (s.card = c ∧ IsMono col 2 s)}

/-- Hunter observed the lower bound $R(n,m) \leq k(n,m)$. -/
theorem erdos_112.variants.ramsey_le (n m : ℕ) : SimpleGraph.classicalRamsey n m ≤ dirRamsey n m := by
  sorry

/-- Hunter observed the upper bound $k(n,m) \leq R(n,m,m)$. -/
theorem erdos_112.variants.le_ramsey3 (n m : ℕ) : dirRamsey n m ≤ ramsey3 n m m := by
  sorry

/-- Hunter's bound $k(n,m) \leq R(n,m,m)$ gives $k(n,m) \leq 3^{n+2m}$. -/
theorem erdos_112.variants.le_three_pow (n m : ℕ) : dirRamsey n m ≤ 3 ^ (n + 2 * m) := by
  sorry

end Erdos112

end
