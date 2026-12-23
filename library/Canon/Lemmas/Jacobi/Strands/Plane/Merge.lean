/-
Two legs on one line merged at a new vertex.
-/
import Canon.Lemmas.Jacobi.Strands.Plane.Order
import Canon.Lemmas.Jacobi.Invariance.STUDiagram
import Mathlib.Data.List.Perm.Basic

/-!
# Two legs merged at a vertex, and STU on lines

Two legs `p`, `q` on one line of a diagram are merged at a new vertex whose slot `i` goes to the
leg called `l`.  For fixed names this gives every diagram with an edge from this slot to this leg,
and STU gives the class from the two orders of the merged legs.

## Main definitions

* `Jacobi.Strands.mergeEquiv`, `Jacobi.Strands.mergeDiagram`, `Jacobi.Strands.mergeCol`
* `Jacobi.Strands.mergedLeg`: the name of a leg after the merging.

## Main results

* `Jacobi.Strands.orderedLegs_eq`: the ordered legs from a list in increasing order.
* `Jacobi.Strands.exists_mergeDiagram_eq`
* `Jacobi.Strands.orderClass_mergeDiagram`: STU.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Classical

noncomputable section

namespace Jacobi.Strands

open Diagram TangleDiagram

variable {t s m n : ℕ}

/-- A list of the legs of a line in increasing order is their list by ranks. -/
theorem orderedLegs_eq (col : Fin s → Fin n) (σ : LegPair col → SignType) (i : Fin n)
    (L : List (Fin s)) (hnd : L.Nodup) (hmem : ∀ a, a ∈ L ↔ col a = i)
    (hpw : L.Pairwise fun a b => ∀ q : LegPair col,
      (q.1 = (a, b) → σ q = 1) ∧ (q.1 = (b, a) → σ q ≠ 1)) :
    orderedLegs col σ i = L := by
  have hP := List.pairwise_iff_getElem.1 hpw
  have hrank : ∀ x (hx : x < L.length), legRank col σ (L[x]) = x := by
    intro x hx
    rw [legRank]
    refine (Finset.card_bij' (t := Finset.range x) (fun q _ => L.idxOf q.1.1)
      (fun y hy => ⟨(L[y]'(lt_trans (Finset.mem_range.1 hy) hx), L[x]),
        fun e => (Finset.mem_range.1 hy).ne ((hnd.getElem_inj_iff).1 e),
        ((hmem _).1 (List.getElem_mem _)).trans ((hmem _).1 (List.getElem_mem _)).symm⟩)
      ?_ ?_ ?_ ?_).trans (Finset.card_range x)
    · intro q hq
      obtain ⟨-, h2, h1⟩ := Finset.mem_filter.1 hq
      have hm : q.1.1 ∈ L := (hmem _).2 (by
        rw [q.2.2, h2]
        exact (hmem _).1 (List.getElem_mem hx))
      obtain ⟨z, hz, hzq⟩ := List.getElem_of_mem hm
      rw [Finset.mem_range, ← hzq, hnd.idxOf_getElem z hz]
      rcases lt_trichotomy z x with h | h | h
      · exact h
      · exact absurd (by subst h; rw [← hzq, h2]) q.2.1
      · exact absurd h1 ((hP x z hx hz h q).2 (Prod.ext hzq.symm h2))
    · intro y hy
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl,
        (hP y x (lt_trans (Finset.mem_range.1 hy) hx) hx (Finset.mem_range.1 hy) _).1 rfl⟩
    · intro q hq
      obtain ⟨-, h2, -⟩ := Finset.mem_filter.1 hq
      refine Subtype.ext (Prod.ext ?_ h2.symm)
      exact List.getElem_idxOf _
    · intro y hy
      exact hnd.idxOf_getElem y _
  refine List.Perm.eq_of_pairwise
    (le := fun a b : Fin s => legRank col σ a ≤ legRank col σ b) ?_ ?_ ?_ ?_
  · intro a b ha hb h1 h2
    have ha : a ∈ L := (hmem a).2 ((mem_orderedLegs col).1 ha)
    obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨y, hy, rfl⟩ := List.getElem_of_mem hb
    rw [hrank x hx, hrank y hy] at h1 h2
    obtain rfl : x = y := le_antisymm h1 h2
    rfl
  · have h := List.pairwise_mergeSort
      (le := fun a b : Fin s => decide (legRank col σ a ≤ legRank col σ b))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2)
      (fun a b => by simpa using le_total _ _) (Finset.univ.filter fun l => col l = i).toList
    exact h.imp fun hab => by simpa using hab
  · refine List.pairwise_iff_getElem.2 fun x y hx hy hxy => ?_
    rw [hrank x hx, hrank y hy]
    exact hxy.le
  · refine List.perm_of_nodup_nodup_toFinset_eq (nodup_orderedLegs col σ i) hnd ?_
    ext a
    simp [mem_orderedLegs, hmem]

section Merge

variable (a : Fin (t + 1)) (i : Fin 3) (p q : Fin (m + 2)) (hpq : p ≠ q) (l : Fin (m + 1))

/-- The names of the legs other than `q`, with `p` called `l`. -/
def mergeLegs : {x : Fin (m + 2) // x ≠ q} ≃ Fin (m + 1) :=
  (finSuccAboveEquiv q).symm.trans (Equiv.swap ((finSuccAboveEquiv q).symm ⟨p, hpq⟩) l)

theorem mergeLegs_left : mergeLegs p q hpq l ⟨p, hpq⟩ = l := by
  simp [mergeLegs]

theorem mergeLegs_symm : (mergeLegs p q hpq l).symm l = ⟨p, hpq⟩ := by
  rw [Equiv.symm_apply_eq, mergeLegs_left]

/-- The new vertex `a` gets the two merged legs. -/
def mergeEquiv : HalfEdge (Fin t) (Fin (m + 2)) ⊕ Fin 2 ≃ HalfEdge (Fin (t + 1)) (Fin (m + 1)) :=
  (fuseEquiv p q hpq).trans
    ((halfEdgeEquiv (finSuccEquiv' a).symm (mergeLegs p q hpq l)).trans
      (Invariance.slotShift a i))

theorem mergeEquiv_inl_inl (x : Fin t) (j : Fin 3) :
    mergeEquiv a i p q hpq l (Sum.inl (Sum.inl (x, j))) = Sum.inl (a.succAbove x, j) := by
  simp [mergeEquiv, fuseEquiv, halfEdgeEquiv, Invariance.slotShift,
    finSuccEquiv'_symm_some, Fin.succAbove_ne]

theorem mergeEquiv_right :
    mergeEquiv a i p q hpq l (Sum.inl (Sum.inr q)) = Sum.inl (a, 1 + i) := by
  simp [mergeEquiv, fuseEquiv, halfEdgeEquiv, Invariance.slotShift]

theorem mergeEquiv_left :
    mergeEquiv a i p q hpq l (Sum.inl (Sum.inr p)) = Sum.inl (a, 2 + i) := by
  simp [mergeEquiv, fuseEquiv, halfEdgeEquiv, Invariance.slotShift, hpq]

theorem mergeEquiv_of_ne {x : Fin (m + 2)} (hq : x ≠ q) (hp : x ≠ p) :
    mergeEquiv a i p q hpq l (Sum.inl (Sum.inr x)) = Sum.inr (mergeLegs p q hpq l ⟨x, hq⟩) := by
  simp [mergeEquiv, fuseEquiv, halfEdgeEquiv, Invariance.slotShift, hq, hp]

theorem mergeEquiv_zero :
    mergeEquiv (m := m) a i p q hpq l (Sum.inr 0) = Sum.inl (a, i) := by
  simp [mergeEquiv, fuseEquiv, halfEdgeEquiv, Invariance.slotShift]

theorem mergeEquiv_one : mergeEquiv (t := t) a i p q hpq l (Sum.inr 1) = Sum.inr l := by
  simp [mergeEquiv, fuseEquiv, halfEdgeEquiv, Invariance.slotShift, mergeLegs_left]

/-- The diagram in which `p` and `q` are merged at the vertex `a`, whose slot `i` goes to `l`. -/
def mergeDiagram (R : Diagram (Fin t) (Fin (m + 2))) : Diagram (Fin (t + 1)) (Fin (m + 1)) :=
  ofPerm (mergeEquiv a i p q hpq l) (Equiv.sumCongr R.pair (Equiv.swap 0 1))
    (fun x => by rcases x with x | x <;> simp)
    (fun x => by
      rcases x with x | x
      · simp [R.pair_ne]
      · fin_cases x <;> simp)

theorem mergeDiagram_pair (R : Diagram (Fin t) (Fin (m + 2))) (h : HalfEdge (Fin t) (Fin (m + 2))) :
    (mergeDiagram a i p q hpq l R).pair (mergeEquiv a i p q hpq l (Sum.inl h)) =
      mergeEquiv a i p q hpq l (Sum.inl (R.pair h)) := by
  simp [mergeDiagram, ofPerm]

theorem mergeDiagram_pair_leg (R : Diagram (Fin t) (Fin (m + 2))) :
    (mergeDiagram a i p q hpq l R).pair (Sum.inr l) = Sum.inl (a, i) := by
  rw [← mergeEquiv_one a i p q hpq l, ← mergeEquiv_zero a i p q hpq l]
  simp [mergeDiagram, ofPerm]

theorem mergeDiagram_injective : Function.Injective (mergeDiagram (t := t) a i p q hpq l) := by
  intro R R' h
  refine Diagram.ext fun x => Sum.inl_injective ((mergeEquiv a i p q hpq l).injective ?_)
  rw [← mergeDiagram_pair, ← mergeDiagram_pair, h]

/-- Every diagram with an edge from the slot to the leg is a merged one. -/
theorem exists_mergeDiagram_eq {D : Diagram (Fin (t + 1)) (Fin (m + 1))}
    (hD : D.pair (Sum.inr l) = Sum.inl (a, i)) : ∃ R, mergeDiagram a i p q hpq l R = D := by
  set P : HalfEdge (Fin t) (Fin (m + 2)) ⊕ Fin 2 → HalfEdge (Fin t) (Fin (m + 2)) ⊕ Fin 2 :=
    fun x => (mergeEquiv a i p q hpq l).symm (D.pair ((mergeEquiv a i p q hpq l) x)) with hP
  have h1 : P (Sum.inr 1) = Sum.inr 0 := by
    simp only [hP, mergeEquiv_one, hD, ← mergeEquiv_zero a i p q hpq l, Equiv.symm_apply_apply]
  have hPP : ∀ x, P (P x) = x := fun x => by simp [hP]
  have h0 : P (Sum.inr 0) = Sum.inr 1 := by rw [← h1, hPP]
  have hl : ∀ h, ∃ h', P (Sum.inl h) = Sum.inl h' := fun h => by
    rcases hx : P (Sum.inl h) with h' | j
    · exact ⟨h', rfl⟩
    · have := hPP (Sum.inl h)
      rw [hx] at this
      fin_cases j
      · exact absurd (h0.symm.trans this) Sum.inr_ne_inl
      · exact absurd (h1.symm.trans this) Sum.inr_ne_inl
  choose r hr using hl
  have hrr : ∀ h, r (r h) = h := fun h => Sum.inl_injective (β := Fin 2) (by
    rw [← hr, ← hr, hPP])
  refine ⟨⟨Function.Involutive.toPerm r hrr, hrr, fun h e => ?_⟩, Diagram.ext fun z => ?_⟩
  · refine D.pair_ne ((mergeEquiv a i p q hpq l) (Sum.inl h))
      ((mergeEquiv a i p q hpq l).symm.injective ?_)
    rw [Equiv.symm_apply_apply]
    exact (hr h).trans (congrArg Sum.inl e)
  · obtain ⟨y, rfl⟩ := (mergeEquiv a i p q hpq l).surjective z
    refine (mergeEquiv a i p q hpq l).symm.injective ?_
    rcases y with h | j
    · rw [mergeDiagram_pair, Equiv.symm_apply_apply]
      exact (hr h).symm
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · rw [show (mergeEquiv a i p q hpq l).symm
          (D.pair (mergeEquiv a i p q hpq l (Sum.inr 0))) = Sum.inr 1 from h0]
        simp [mergeDiagram, ofPerm]
      · rw [show (mergeEquiv a i p q hpq l).symm
          (D.pair (mergeEquiv a i p q hpq l (Sum.inr 1))) = Sum.inr 0 from h1]
        simp [mergeDiagram, ofPerm]

/-- The vertex of a vertex after the merging. -/
def mergeVertex : Fin t ⊕ Fin (m + 2) → Fin (t + 1) ⊕ Fin (m + 1) :=
  Sum.elim (fun x => Sum.inl (a.succAbove x)) fun x =>
    if h : x = q ∨ x = p then Sum.inl a
    else Sum.inr (mergeLegs p q hpq l ⟨x, fun e => h (Or.inl e)⟩)

theorem vertexOf_mergeEquiv (h : HalfEdge (Fin t) (Fin (m + 2))) :
    vertexOf (mergeEquiv a i p q hpq l (Sum.inl h)) = mergeVertex a p q hpq l (vertexOf h) := by
  rcases h with ⟨x, j⟩ | x
  · rw [mergeEquiv_inl_inl]; rfl
  · rcases eq_or_ne x q with rfl | hq
    · rw [mergeEquiv_right]; simp [mergeVertex, vertexOf]
    rcases eq_or_ne x p with rfl | hp
    · rw [mergeEquiv_left]; simp [mergeVertex, vertexOf]
    · rw [mergeEquiv_of_ne a i p q hpq l hq hp]; simp [mergeVertex, vertexOf, hq, hp]

/-- The lines of the legs after the merging. -/
def mergeCol (col : Fin (m + 2) → Fin n) (x : Fin (m + 1)) : Fin n :=
  col ((mergeLegs p q hpq l).symm x).1

theorem mergeCol_self (col : Fin (m + 2) → Fin n) : mergeCol p q hpq l col l = col p := by
  rw [mergeCol, mergeLegs_symm]

/-- A component without legs stays one after the merging. -/
theorem isLegLinked_of_mergeDiagram {R : Diagram (Fin t) (Fin (m + 2))}
    (h : (mergeDiagram a i p q hpq l R).IsLegLinked) : R.IsLegLinked := by
  have key : ∀ {b c}, (mergeDiagram a i p q hpq l R).Linked b c → ∀ (k : Fin (m + 1)),
      c = Sum.inr k → ∀ x, b = Sum.inl (a.succAbove x) →
        ∃ y, R.Linked (Sum.inl x) (Sum.inr y) := by
    intro b c hbc k hc
    induction hbc using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun x hx => absurd (hc.symm.trans hx) Sum.inr_ne_inl
    | head hac _ ih =>
      intro x hx
      obtain ⟨z, hz, hz'⟩ := hac
      rcases z with ⟨w, j⟩ | z
      · obtain rfl : w = a.succAbove x := Sum.inl_injective (hz.trans hx)
        rw [← mergeEquiv_inl_inl a i p q hpq l, mergeDiagram_pair, vertexOf_mergeEquiv] at hz'
        rcases hp : R.pair (Sum.inl (x, j)) with ⟨y, j'⟩ | y
        · rw [hp] at hz'
          obtain ⟨z, hz⟩ := ih y hz'.symm
          refine ⟨z, Linked.trans ?_ hz⟩
          simpa [hp, vertexOf] using R.linked_pair (Sum.inl (x, j))
        · exact ⟨y, by simpa [hp, vertexOf] using R.linked_pair (Sum.inl (x, j))⟩
      · exact absurd (hz.trans hx) Sum.inr_ne_inl
  intro x
  obtain ⟨k, hk⟩ := h (a.succAbove x)
  exact key hk k rfl x rfl

/-- The name after the merging of a leg from before it. -/
def mergedLeg (x : Fin (m + 2)) : Fin (m + 1) :=
  if h : x = q then l else mergeLegs p q hpq l ⟨x, h⟩

theorem mergedLeg_left : mergedLeg p q hpq l p = l := by
  rw [mergedLeg, dif_neg hpq, mergeLegs_left]

theorem mergedLeg_right : mergedLeg p q hpq l q = l := by simp [mergedLeg]

theorem mergedLeg_symm (x : Fin (m + 1)) :
    mergedLeg p q hpq l ((mergeLegs p q hpq l).symm x).1 = x := by
  rw [mergedLeg, dif_neg ((mergeLegs p q hpq l).symm x).2]
  simp

/-- The legs that get the name `x`, with the first of the merged ones given by `first`. -/
def unmergeList (first second : Fin (m + 2)) (x : Fin (m + 1)) : List (Fin (m + 2)) :=
  if x = l then [first, second] else [((mergeLegs p q hpq l).symm x).1]

theorem mem_unmergeList {x : Fin (m + 1)} {y : Fin (m + 2)} :
    y ∈ unmergeList p q hpq l p q x ↔ mergedLeg p q hpq l y = x := by
  rw [unmergeList]
  constructor
  · split_ifs with hx
    · subst hx
      rw [List.mem_pair]
      rintro (rfl | rfl)
      exacts [mergedLeg_left _ _ hpq _, mergedLeg_right _ _ hpq _]
    · rw [List.mem_singleton]
      rintro rfl
      exact mergedLeg_symm p q hpq l x
  · rintro rfl
    by_cases hy : y = q
    · subst hy
      simp [mergedLeg_right]
    split_ifs with hx
    · rw [mergedLeg, dif_neg hy, ← Equiv.eq_symm_apply, mergeLegs_symm] at hx
      simp [show y = p from congrArg Subtype.val hx]
    · simp [mergedLeg, hy]

variable (col : Fin (m + 2) → Fin n) (hc : col p = col q)

include hc in
theorem mergeCol_mergedLeg (x : Fin (m + 2)) :
    mergeCol p q hpq l col (mergedLeg p q hpq l x) = col x := by
  by_cases hx : x = q
  · subst hx
    rw [mergedLeg_right, mergeCol_self, hc]
  · simp [mergedLeg, hx, mergeCol]

/-- The list of a line after the merging, for heights. -/
def heightList (h : Fin (m + 1) → ℝ) (i' : Fin n) : List (Fin (m + 1)) :=
  (Finset.univ.filter fun x => mergeCol p q hpq l col x = i').toList.mergeSort
    fun x y => decide (h x ≤ h y)

include hc in
/-- The legs by signs that refine those from heights. -/
theorem orderedLegs_split {σ' : LegPair col → SignType} (h : Fin (m + 1) → ℝ)
    (hh : ∀ x y, x ≠ y → mergeCol p q hpq l col x = mergeCol p q hpq l col y → h x ≠ h y)
    (hσ : ∀ z : LegPair col, mergedLeg p q hpq l z.1.1 ≠ mergedLeg p q hpq l z.1.2 →
      σ' z = SignType.sign (h (mergedLeg p q hpq l z.1.2) - h (mergedLeg p q hpq l z.1.1)))
    {r r' : Fin (m + 2)} (hr : List.Perm [r, r'] [p, q])
    (hrr : ∀ z : LegPair col, (z.1 = (r, r') → σ' z = 1) ∧ (z.1 = (r', r) → σ' z ≠ 1))
    (i' : Fin n) : orderedLegs col σ' i' =
      (heightList p q hpq l col h i').flatMap (unmergeList p q hpq l r r') := by
  have hperm : ∀ x, (unmergeList p q hpq l r r' x).Perm (unmergeList p q hpq l p q x) := fun x => by
    simp only [unmergeList]
    split_ifs <;> [exact hr; exact List.Perm.refl _]
  have hmem : ∀ x y, y ∈ unmergeList p q hpq l r r' x ↔ mergedLeg p q hpq l y = x := fun x y =>
    (hperm x).mem_iff.trans (mem_unmergeList p q hpq l)
  have hL : ∀ x, x ∈ heightList p q hpq l col h i' ↔ mergeCol p q hpq l col x = i' := fun x => by
    simp [heightList, (List.mergeSort_perm _ _).mem_iff]
  have hnd : (heightList p q hpq l col h i').Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)
  have hpw : (heightList p q hpq l col h i').Pairwise fun x y => x ≠ y ∧ h x ≤ h y := by
    refine hnd.and ?_
    have := List.pairwise_mergeSort
      (le := fun x y : Fin (m + 1) => decide (h x ≤ h y))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2)
      (fun a b => by simpa using le_total _ _)
      (Finset.univ.filter fun x => mergeCol p q hpq l col x = i').toList
    exact this.imp fun hxy => by simpa using hxy
  refine orderedLegs_eq _ _ _ _ ?_ (fun y => ?_) ?_
  · rw [List.nodup_flatMap]
    refine ⟨fun x _ => (hperm x).nodup_iff.2 ?_, hnd.imp fun {x y} hxy => ?_⟩
    · simp only [unmergeList]
      split_ifs <;> simp [hpq]
    · intro z hz hz'
      exact hxy (((hmem x z).1 hz).symm.trans ((hmem y z).1 hz'))
  · rw [List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, hy⟩
      rw [← mergeCol_mergedLeg p q hpq l col hc y, (hmem x y).1 hy]
      exact (hL x).1 hx
    · intro hy
      exact ⟨_, (hL _).2 (by rw [mergeCol_mergedLeg p q hpq l col hc, hy]), (hmem _ y).2 rfl⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun x _ => ?_, hpw.imp_of_mem fun {x y} hx hy hxy y₁ h1 y₂ h2 z => ?_⟩
    · simp only [unmergeList]
      split_ifs
      · exact List.pairwise_pair.2 hrr
      · exact List.pairwise_singleton _ _
    · have e1 := (hmem x y₁).1 h1
      have e2 := (hmem y y₂).1 h2
      have hlt : h x < h y := hxy.2.lt_of_ne
        (hh x y hxy.1 (((hL x).1 hx).trans ((hL y).1 hy).symm))
      constructor
      · intro ez
        rw [hσ z (by rw [ez]; simpa [e1, e2] using hxy.1), ez]
        simp [e1, e2, sign_pos (sub_pos.2 hlt)]
      · intro ez
        rw [hσ z (by rw [ez]; simpa [e1, e2] using hxy.1.symm), ez]
        simp [e1, e2, sign_neg (sub_neg.2 hlt)]

include hc in
/-- **STU on lines.** -/
theorem orderClass_mergeDiagram (R : Diagram (Fin t) (Fin (m + 2)))
    (h : Fin (m + 1) → ℝ)
    (hh : ∀ x y, x ≠ y → mergeCol p q hpq l col x = mergeCol p q hpq l col y → h x ≠ h y)
    (σ : LegPair (mergeCol p q hpq l col) → SignType)
    (hσ : ∀ z, σ z = SignType.sign (h z.1.2 - h z.1.1)) (σ₁ σ₂ : LegPair col → SignType)
    (h₁ : ∀ z : LegPair col, mergedLeg p q hpq l z.1.1 ≠ mergedLeg p q hpq l z.1.2 →
      σ₁ z = SignType.sign (h (mergedLeg p q hpq l z.1.2) - h (mergedLeg p q hpq l z.1.1)))
    (h₂ : ∀ z : LegPair col, mergedLeg p q hpq l z.1.1 ≠ mergedLeg p q hpq l z.1.2 →
      σ₂ z = SignType.sign (h (mergedLeg p q hpq l z.1.2) - h (mergedLeg p q hpq l z.1.1)))
    (hpq₁ : ∀ z : LegPair col, (z.1 = (p, q) → σ₁ z = 1) ∧ (z.1 = (q, p) → σ₁ z ≠ 1))
    (hpq₂ : ∀ z : LegPair col, (z.1 = (q, p) → σ₂ z = 1) ∧ (z.1 = (p, q) → σ₂ z ≠ 1)) :
    orderClass (mergeDiagram a i p q hpq l R) (mergeCol p q hpq l col) σ =
      orderClass R col σ₁ - orderClass R col σ₂ := by
  set e := mergeLegs p q hpq l
  set L := heightList p q hpq l col h with hL
  have hLσ : ∀ i', orderedLegs (mergeCol p q hpq l col) σ i' = L i' := fun i' => by
    refine orderedLegs_eq _ _ _ _ ((List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _))
      (fun x => by simp [hL, heightList, (List.mergeSort_perm _ _).mem_iff]) ?_
    have hnd : (L i').Nodup := (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)
    refine (hnd.and (List.pairwise_mergeSort
      (le := fun x y : Fin (m + 1) => decide (h x ≤ h y))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2)
      (fun a b => by simpa using le_total _ _) _)).imp_of_mem fun {x y} hx hy hxy z => ?_
    have hmem : ∀ w, w ∈ L i' → mergeCol p q hpq l col w = i' := fun w hw => by
      simpa [hL, heightList, (List.mergeSort_perm _ _).mem_iff] using hw
    have hlt : h x < h y := (of_decide_eq_true hxy.2).lt_of_ne
      (hh x y hxy.1 ((hmem x hx).trans (hmem y hy).symm))
    constructor <;> intro ez <;> rw [hσ, ez]
    · simp [sign_pos (sub_pos.2 hlt)]
    · simp [sign_neg (sub_neg.2 hlt)]
  have hL₁ := orderedLegs_split p q hpq l col hc h hh h₁ (List.Perm.refl _) hpq₁
  have hL₂ := orderedLegs_split p q hpq l col hc h hh h₂ (List.Perm.swap p q []) hpq₂
  by_cases hR : R.IsLegLinked
  · set G := orderDiagram R col hR σ₁ with hG
    have hl : l ∈ L (col p) := by
      simp [hL, heightList, (List.mergeSort_perm _ _).mem_iff, mergeCol_self]
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hl
    have hsplit : G.legs (col p) = A.flatMap (unmergeList p q hpq l p q) ++
        p :: q :: B.flatMap (unmergeList p q hpq l p q) := by
      show orderedLegs col σ₁ (col p) = _
      rw [hL₁, ← hL, hAB, List.flatMap_append, List.flatMap_cons]
      simp [unmergeList]
    have hstu := TangleSpace.of_stu (k := ℝ) (κ := fun _ : Fin n => SiteKind.interval) G
      (s := col p) (p := p) (q := q) hpq (Or.inl rfl) hsplit
    have h2 : orderClass R col σ₂ = TangleSpace.of ℝ _ (G.permLegs (Equiv.swap p q)) := by
      rw [orderClass, dif_pos hR]
      congr 1
      have : orderedLegs col σ₂ = fun i' => (orderedLegs col σ₁ i').map (Equiv.swap p q) := by
        funext i'
        rw [hL₁, hL₂, List.map_flatMap]
        refine List.flatMap_congr fun x _ => ?_
        simp only [unmergeList]
        split_ifs with hx
        · simp
        · rw [List.map_singleton, Equiv.swap_apply_of_ne_of_ne ?_ (e.symm x).2]
          intro he
          have := mergedLeg_symm p q hpq l x
          rw [he, mergedLeg_left] at this
          exact hx this.symm
      simp only [orderDiagram, TangleDiagram.permLegs, this]
      rfl
    set f := (finSuccEquiv' a).symm
    set E₀ := (G.fuse p q hpq).graph.map (halfEdgeEquiv f e) with hE₀
    have he : mergeDiagram a i p q hpq l R = E₀.conj (Invariance.slotShift a i) := by
      ext z
      simp [hE₀, mergeDiagram, mergeEquiv, TangleDiagram.fuse, ofPerm, f, e]
      rfl
    have hlf : E₀.IsLegLinked :=
      Invariance.isLegLinked_rename f e (G.fuse p q hpq).linked_leg
    rw [he, orderClass_conj_slotShift, orderClass, dif_pos hlf, h2, orderClass, dif_pos hR, ← hstu]
    refine TangleSpace.of_iso ⟨f, e, rfl, fun i' => ?_⟩
    show orderedLegs (mergeCol p q hpq l col) σ i' =
      ((orderedLegs col σ₁ i').filterMap fun x : Fin (m + 2) =>
        if h : x ≠ q then some (⟨x, h⟩ : {x // x ≠ q}) else none).map e
    rw [hLσ, hL₁, ← hL, List.filterMap_flatMap, List.map_flatMap]
    refine ((List.flatMap_congr fun x _ => ?_).trans (List.flatMap_singleton' _)).symm
    simp only [unmergeList]
    split_ifs with hx
    · subst hx
      simp [hpq, e, mergeLegs_left]
    · simp [e, ((mergeLegs p q hpq l).symm x).2]
  · have hD : ¬(mergeDiagram a i p q hpq l R).IsLegLinked :=
      fun h' => hR (isLegLinked_of_mergeDiagram a i p q hpq l h')
    rw [orderClass, orderClass, orderClass, dif_neg hR, dif_neg hD, dif_neg hR, sub_zero]

end Merge

end Jacobi.Strands

end
