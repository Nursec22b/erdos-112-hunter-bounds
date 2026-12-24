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

/-- Multicolour Ramsey for three colours: if `S` has at least `3 ^ ∑ i, p i` vertices, then some
colour `i` has a monochromatic set of size `p i` inside `S`. -/
private lemma exists_isMono (col : Sym2 V → Fin 3) (k : ℕ) : ∀ (p : Fin 3 → ℕ), ∑ i, p i = k →
    ∀ S : Finset V, 3 ^ k ≤ S.card → ∃ i, ∃ s ⊆ S, s.card = p i ∧ IsMono col i s := by
  classical
  induction k with
  | zero => exact fun p hp S _ ↦ ⟨0, ∅, by simp, by simp_all, by simp [IsMono]⟩
  | succ k ih =>
    intro p hp S hS
    by_cases h0 : ∃ i, p i = 0
    · obtain ⟨i, hi⟩ := h0
      exact ⟨i, ∅, by simp, by simp [hi], by simp [IsMono]⟩
    push Not at h0
    obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le (by positivity) hS)
    obtain ⟨i, hi⟩ : ∃ i, 3 ^ k ≤ ((S.erase v).filter fun x ↦ col s(v, x) = i).card := by
      by_contra! h
      have h1 := Finset.card_eq_sum_card_fiberwise (s := S.erase v) (t := Finset.univ)
        (f := fun x ↦ col s(v, x)) (by simp [Set.MapsTo])
      have h2 := h 0; have h3 := h 1; have h4 := h 2
      rw [Finset.card_erase_of_mem hv, Fin.sum_univ_three] at h1
      omega
    have hsum : ∑ j, Function.update p i (p i - 1) j = k := by
      have h1 := Finset.sum_update_of_mem (Finset.mem_univ i) p (p i - 1)
      have h2 := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i)
      rw [Finset.sdiff_singleton_eq_erase] at h1
      have h3 := h0 i
      omega
    obtain ⟨j, s, hs, hc, hm⟩ := ih _ hsum _ hi
    have hsS : s ⊆ S := fun x hx ↦ Finset.mem_of_mem_erase (Finset.mem_filter.1 (hs hx)).1
    by_cases hj : j = i
    · subst hj
      have hvs : v ∉ s := fun h ↦ by simpa using hs h
      refine ⟨j, insert v s, Finset.insert_subset hv hsS, ?_, ?_⟩
      · have := h0 j
        rw [Finset.card_insert_of_notMem hvs, hc, Function.update_self]
        omega
      · have hcol : ∀ x ∈ s, col s(v, x) = j := fun x hx ↦ (Finset.mem_filter.1 (hs hx)).2
        intro x hx y hy hxy
        rcases Finset.mem_insert.1 hx with rfl | hx' <;>
          rcases Finset.mem_insert.1 hy with rfl | hy'
        · exact absurd rfl hxy
        · exact hcol y hy'
        · rw [Sym2.eq_swap]; exact hcol x hx'
        · exact hm x hx' y hy' hxy
    · exact ⟨j, s, hsS, by rw [hc, Function.update_of_ne hj], hm⟩

/-- Every three-colouring on `3 ^ (n + 2 * m)` vertices has one of the monochromatic sets required
by `ramsey3 n m m`. -/
private lemma ramsey3_property (n m : ℕ) (col : Sym2 (Fin (3 ^ (n + 2 * m))) → Fin 3) :
    ∃ s : Finset (Fin (3 ^ (n + 2 * m))), (s.card = n ∧ IsMono col 0 s) ∨
      (s.card = m ∧ IsMono col 1 s) ∨ (s.card = m ∧ IsMono col 2 s) := by
  obtain ⟨i, s, -, hc, hm⟩ := exists_isMono col (n + 2 * m) ![n, m, m]
    (by simp [Fin.sum_univ_three]; omega) Finset.univ (by simp)
  fin_cases i
  · exact ⟨s, .inl ⟨hc, hm⟩⟩
  · exact ⟨s, .inr (.inl ⟨hc, hm⟩)⟩
  · exact ⟨s, .inr (.inr ⟨hc, hm⟩)⟩

/-- Colour a pair `0` if it carries no arc, `1` if it carries an increasing arc and `2`
otherwise. A set of colour `1` or `2` is a transitive tournament when sorted. -/
private lemma erdosRadoProperty_of_ramsey3 {n m N : ℕ}
    (h : ∀ col : Sym2 (Fin N) → Fin 3, ∃ s : Finset (Fin N), (s.card = n ∧ IsMono col 0 s) ∨
      (s.card = m ∧ IsMono col 1 s) ∨ (s.card = m ∧ IsMono col 2 s)) :
    ErdosRadoProperty n m N := by
  classical
  intro G
  let f : Fin N → Fin N → Fin 3 := fun x y ↦
    if G.Adj (min x y) (max x y) then 1 else if G.Adj (max x y) (min x y) then 2 else 0
  obtain ⟨s, ⟨hc, hm⟩ | ⟨hc, hm⟩ | ⟨hc, hm⟩⟩ :=
    h (Sym2.lift ⟨f, fun x y ↦ by simp only [f, min_comm, max_comm]⟩)
  · refine .inl ⟨s, hc, fun x hx y hy hxy hadj ↦ ?_⟩
    have h1 : f x y = 0 := hm x hx y hy hxy
    have h2 : G.Adj x y ∨ G.Adj y x := hadj.2
    rcases le_total x y with hle | hle <;> simp only [f, hle, min_eq_left, max_eq_right,
      min_eq_right, max_eq_left] at h1 <;> split_ifs at h1 <;> tauto
  · refine .inr ⟨s.sort (· ≤ ·), by simpa using hc, s.sort_nodup _, ?_⟩
    refine (s.sortedLT_sort.pairwise).imp_of_mem fun {x y} hx hy hxy ↦ ?_
    have h1 : f x y = 1 := hm x (by simpa using hx) y (by simpa using hy) hxy.ne
    simp only [f, hxy.le, min_eq_left, max_eq_right] at h1
    split_ifs at h1 <;> first | assumption | simp at h1
  · refine .inr ⟨(s.sort (· ≤ ·)).reverse, by simpa using hc,
      List.nodup_reverse.2 (s.sort_nodup _), List.pairwise_reverse.2 ?_⟩
    refine (s.sortedLT_sort.pairwise).imp_of_mem fun {x y} hx hy hxy ↦ ?_
    have h1 : f x y = 2 := hm x (by simpa using hx) y (by simpa using hy) hxy.ne
    simp only [f, hxy.le, min_eq_left, max_eq_right] at h1
    split_ifs at h1 <;> first | assumption | simp at h1

/-- Hunter observed the lower bound $R(n,m) \leq k(n,m)$. -/
theorem erdos_112.variants.ramsey_le (n m : ℕ) : SimpleGraph.classicalRamsey n m ≤ dirRamsey n m := by
  have hN : ErdosRadoProperty n m (dirRamsey n m) :=
    Nat.sInf_mem (s := {N | ErdosRadoProperty n m N})
      ⟨_, erdosRadoProperty_of_ramsey3 (ramsey3_property n m)⟩
  refine Nat.sInf_le fun C ↦ ?_
  rcases hN ⟨fun x y ↦ x < y ∧ ¬ C.Adj x y⟩ with ⟨s, hc, hs⟩ | ⟨l, hl, hnd, hp⟩
  · let e := (s.equivFinOfCardEq hc).symm
    refine .inl ⟨⟨⟨fun i ↦ (e i : Fin _), fun {i j} hij ↦ ?_⟩,
      Subtype.val_injective.comp e.injective⟩⟩
    have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij.ne (e.injective (Subtype.ext h))
    have h1 := hs (e i).2 (e j).2 hne
    by_contra hC
    rcases lt_or_gt_of_ne hne with h | h
    · exact h1 ⟨hne, .inl ⟨h, hC⟩⟩
    · exact h1 ⟨hne, .inr ⟨h, fun h' ↦ hC h'.symm⟩⟩
  · refine .inr ⟨⟨⟨fun i ↦ l.get (i.cast hl.symm), fun {i j} hij ↦ ?_⟩,
      (List.nodup_iff_injective_get.1 hnd).comp (Fin.cast_injective _)⟩⟩
    rw [List.pairwise_iff_get] at hp
    rcases lt_or_gt_of_ne hij.ne with h | h
    · exact ⟨(hp _ _ h).1.ne, (hp _ _ h).2⟩
    · exact ⟨(hp _ _ h).1.ne', fun h' ↦ (hp _ _ h).2 h'.symm⟩

/-- Hunter observed the upper bound $k(n,m) \leq R(n,m,m)$. -/
theorem erdos_112.variants.le_ramsey3 (n m : ℕ) : dirRamsey n m ≤ ramsey3 n m m := by
  exact Nat.sInf_le <| erdosRadoProperty_of_ramsey3 <|
    Nat.sInf_mem (s := {N | ∀ col : Sym2 (Fin N) → Fin 3, ∃ s : Finset (Fin N),
      (s.card = n ∧ IsMono col 0 s) ∨ (s.card = m ∧ IsMono col 1 s) ∨
        (s.card = m ∧ IsMono col 2 s)}) ⟨_, ramsey3_property n m⟩

/-- Hunter's bound $k(n,m) \leq R(n,m,m)$ gives $k(n,m) \leq 3^{n+2m}$. -/
theorem erdos_112.variants.le_three_pow (n m : ℕ) : dirRamsey n m ≤ 3 ^ (n + 2 * m) := by
  exact Nat.sInf_le (erdosRadoProperty_of_ramsey3 (ramsey3_property n m))

end Erdos112

end
