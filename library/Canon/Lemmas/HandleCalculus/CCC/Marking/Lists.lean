/-
The list of the crossings on a curve of a marking, in the order of their positions.
-/
import Canon.Lemmas.HandleCalculus.CCC.Marking.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card

/-!
# Curves of a marking as lists

A curve of a marking meets its crossings in the order of their positions.  Here that list is
taken, with the elementary facts about neighbours on it, and its reading as a list of crossings
of the two pairs of colours of the curve.

## Main definitions and results

* `HandleCalculus.Marking.curveList`, `HandleCalculus.Marking.eq_curveList`.
* `HandleCalculus.Marking.curveWord`: the list read in the two pairs of colours.
-/

open Function

noncomputable section

namespace HandleCalculus

namespace Marking

variable {I : Type*} {col : I → Fin 3} {X : Type} [Finite X]

open Classical in
/-- The crossings on the curve `i`, by increasing position. -/
def curveList (M : Marking col X) (i : I) : List X :=
  haveI := Fintype.ofFinite X
  (Finset.univ.filter fun x => M.On x i).toList.mergeSort
    fun x y => decide (M.pos x i ≤ M.pos y i)

variable {M : Marking col X} {i : I}

/-- The list holds the crossings on the curve. -/
theorem mem_curveList {x : X} : x ∈ M.curveList i ↔ M.On x i := by
  classical
  simp [curveList]

/-- The list has no repetition. -/
theorem nodup_curveList : (M.curveList i).Nodup := by
  classical
  exact (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)

/-- The positions increase along the list. -/
theorem pairwise_curveList : (M.curveList i).Pairwise fun x y => M.pos x i < M.pos y i := by
  classical
  have h : (M.curveList i).Pairwise fun x y => decide (M.pos x i ≤ M.pos y i) = true :=
    List.pairwise_mergeSort
      (fun a b c hab hbc => decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
      (fun a b => by simp [le_total]) _
  refine (h.and nodup_curveList).imp_of_mem fun {a b} ha hb hab =>
    (of_decide_eq_true hab.1).lt_of_ne fun he => hab.2 ?_
  exact (mem_curveList.1 ha).pos_inj (mem_curveList.1 hb) he

/-- The list is the only increasing list of the crossings on the curve. -/
theorem eq_curveList {l : List X} (hl : l.Pairwise fun x y => M.pos x i < M.pos y i)
    (hmem : ∀ x, x ∈ l ↔ M.On x i) : l = M.curveList i := by
  refine ((List.perm_ext_iff_of_nodup (hl.imp fun h e => (e ▸ h).false) nodup_curveList).2
    fun x => (hmem x).trans mem_curveList.symm).eq_of_pairwise ?_ hl pairwise_curveList
  exact fun a b _ _ hab hba => (lt_asymm hab hba).elim

/-- Neighbours on a curve are neighbours in its list. -/
theorem exists_split {x y : X} (hx : M.On x i) (hy : M.On y i) (hlt : M.pos x i < M.pos y i)
    (hadj : M.Adjacent x y i) : ∃ u v, M.curveList i = u ++ ([x, y] ++ v) := by
  have hnd := nodup_curveList (M := M) (i := i)
  have hp := pairwise_curveList (M := M) (i := i)
  obtain ⟨u, w, hl⟩ := List.append_of_mem (mem_curveList.2 hx)
  rw [hl, List.pairwise_append, List.pairwise_cons] at hp
  obtain ⟨-, ⟨hxw, hw⟩, huw⟩ := hp
  have hyw : y ∈ w := by
    have h := mem_curveList.2 hy
    rw [hl, List.mem_append, List.mem_cons] at h
    rcases h with h | rfl | h
    · exact absurd (huw y h x (List.mem_cons_self ..)) hlt.asymm
    · exact (lt_irrefl _ hlt).elim
    · exact h
  cases w with
  | nil => simp at hyw
  | cons z w =>
    rcases List.mem_cons.1 hyw with rfl | hyw'
    · exact ⟨u, w, by simpa using hl⟩
    · refine ((hadj z (mem_curveList.1 (hl ▸ by simp))).1 ⟨hxw z (List.mem_cons_self ..), ?_⟩).elim
      exact (List.pairwise_cons.1 hw).1 y hyw'

/-- Exchanging two neighbours: the new list when the order of exactly these two changes. -/
theorem curveList_swap {N : Marking col X} {a b : X} {u v : List X}
    (hl : M.curveList i = u ++ ([a, b] ++ v)) (hon : ∀ x, N.On x i ↔ M.On x i)
    (hba : N.pos b i < N.pos a i)
    (hkeep : ∀ x y, M.On x i → M.On y i → M.pos x i < M.pos y i →
      ¬(x = a ∧ y = b) → N.pos x i < N.pos y i) :
    N.curveList i = u ++ ([b, a] ++ v) := by
  have hnd := nodup_curveList (M := M) (i := i)
  have hp := pairwise_curveList (M := M) (i := i)
  have hmem : ∀ x, x ∈ u ++ ([a, b] ++ v) → M.On x i := fun x hx => mem_curveList.1 (hl ▸ hx)
  rw [hl, List.nodup_append] at hnd
  obtain ⟨-, hnd₂, hu⟩ := hnd
  rw [List.nodup_append] at hnd₂
  obtain ⟨-, -, hv⟩ := hnd₂
  rw [hl] at hp
  have hua : ∀ x ∈ u, x ≠ a := fun x hx => hu x hx a (by simp)
  have hvb : ∀ y ∈ v, y ≠ b := fun y hy e => hv b (by simp) y hy e.symm
  have hk : (u ++ ([a, b] ++ v)).Pairwise
      fun x y => x = a ∧ y = b ∨ N.pos x i < N.pos y i := by
    refine hp.imp_of_mem fun {x y} hx hy h => ?_
    by_cases e : x = a ∧ y = b
    · exact .inl e
    · exact .inr (hkeep x y (hmem x hx) (hmem y hy) h e)
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons] at hk
  obtain ⟨hku, ⟨⟨-, -⟩, hkv, hkab⟩, hkuv⟩ := hk
  refine (eq_curveList ?_ fun x => ?_).symm
  · simp only [List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.Pairwise.nil, and_true, forall_eq, false_imp_iff,
      implies_true]
    refine ⟨hku.imp_of_mem fun {x y} hx _ h => h.resolve_left fun e => hua x hx e.1,
      ⟨hba, hkv.imp_of_mem fun {x y} _ hy h => h.resolve_left fun e => hvb y hy e.2,
        fun x hx y hy => ?_⟩,
      fun x hx y hy => ?_⟩
    · exact (hkab x (by tauto) y hy).resolve_left fun e => hvb y hy e.2
    · exact (hkuv x hx y (by tauto)).resolve_left fun e => hua x hx e.1
  · rw [hon, ← mem_curveList, hl]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto

/-- A crossing that misses `a` or `b`, as a member of one of the two sets of crossings. -/
def toPair (M : Marking col X) (a b : Fin 3) (x : X) :
    Option ({x // M.miss x = a} ⊕ {x // M.miss x = b}) :=
  if h : M.miss x = a then some (.inl ⟨x, h⟩)
  else if h' : M.miss x = b then some (.inr ⟨x, h'⟩) else none

/-- The list of a curve read in the crossings that miss `a` and those that miss `b`. -/
def curveWord (M : Marking col X) (a b : Fin 3) (i : I) :
    List ({x // M.miss x = a} ⊕ {x // M.miss x = b}) :=
  (M.curveList i).filterMap (M.toPair a b)

/-- The crossing of a member of one of two sets of crossings. -/
def forget {M : Marking col X} {a b : Fin 3} :
    {x // M.miss x = a} ⊕ {x // M.miss x = b} → X :=
  Sum.elim Subtype.val Subtype.val

omit [Finite X] in
/-- Different members of two different sets are different crossings. -/
theorem forget_injective {a b : Fin 3} (hab : a ≠ b) : Injective (forget (M := M) (a := a) (b := b)) := by
  rintro (⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩) (rfl : x = y)
  · rfl
  · exact absurd (hx.symm.trans hy) hab
  · exact absurd (hy.symm.trans hx) hab
  · rfl

/-- The word of a curve forgets to its list. -/
theorem map_forget_curveWord {a b : Fin 3} (hab : a ≠ b) (ha : col i ≠ a) (hb : col i ≠ b) :
    (M.curveWord a b i).map forget = M.curveList i := by
  rw [curveWord, List.map_filterMap]
  refine (List.filterMap_congr fun x hx => ?_).trans List.filterMap_some
  have h := (mem_curveList.1 hx).1
  unfold toPair
  split_ifs with h₁ h₂
  · rfl
  · rfl
  · exfalso
    revert h h₁ h₂ hab ha hb
    generalize M.miss x = m, col i = c
    revert a b c m
    decide

/-- Membership in the word of a curve. -/
theorem mem_curveWord {a b : Fin 3} (hab : a ≠ b) (ha : col i ≠ a) (hb : col i ≠ b)
    {s : {x // M.miss x = a} ⊕ {x // M.miss x = b}} :
    s ∈ M.curveWord a b i ↔ M.On (forget s) i := by
  rw [← mem_curveList, ← map_forget_curveWord hab ha hb, List.mem_map_of_injective
    (forget_injective hab)]

end Marking

end HandleCalculus

end
