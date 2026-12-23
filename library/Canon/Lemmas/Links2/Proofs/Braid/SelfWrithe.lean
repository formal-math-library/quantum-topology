/-
The self-writhe of a component of a closed braid is its entry on the diagonal of the linking matrix.
-/
import Canon.Bridge.Proofs.Braid.Closure
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ClosedBraidSeries
import Canon.ReshetikhinTuraev.LinkingMatrix

/-!
# The self-writhe of a component of a closed braid

`Canon.FiniteType.LMO.closedBraidSelfWrithe w c` counts, with signs, the crossings at which the
component `c` of the closure of the braid word `w` crosses itself.  The official linking matrix
`ReshetikhinTuraev.linkingMatrix w` of the closure has this number, the framing of the component in
the blackboard framing, on its diagonal.  More generally, the signed number of crossings of two
components is an entry of this matrix.

## Main definitions and results

* `Published2.Links.Braid.closureComponentEquiv w`: the components of the closure in both versions.
* `Published2.Links.Braid.closedBraidSelfWrithe_eq_linkingMatrix`: the self-writhe is the entry on
  the diagonal.
-/

noncomputable section

namespace Published2.Links.Braid

open Canon Canon.BraidWord Canon.FiniteType.LMO ReshetikhinTuraev

variable {n : ℕ}

/-- A number attached to one unordered pair of points, summed over the ordered pairs of points with
a property. -/
theorem sum_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Prop) [DecidablePred P] {u v : ι}
    (h : u ≠ v) (s : ℤ) :
    ∑ a, ∑ b, (if P a ∧ P b then
        (if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then s else 0) else 0) =
      2 * if P u ∧ P v then s else 0 := by
  have key : ∀ a b, (if P a ∧ P b then
      (if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then s else 0) else 0) =
      (if a = u then if b = v then (if P u ∧ P v then s else 0) else 0 else 0) +
        if a = v then if b = u then (if P u ∧ P v then s else 0) else 0 else 0 := by
    intro a b
    by_cases hau : a = u
    · subst hau
      by_cases hbv : b = v
      · subst hbv
        simp [h]
      · simp [hbv, h]
    · by_cases hav : a = v
      · subst hav
        by_cases hbu : b = u
        · subst hbu
          simp [hau, and_comm]
        · simp [hbu, hau]
      · simp [hau, hav]
  simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, two_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- The sum over all pairs of strands whose names lie in one set of the signed number of their
crossings is twice the signed number of the crossings of two strands with names in this set. -/
theorem sum_crossingAux {κ : Type*} [DecidableEq κ] (c : κ) (f : Fin n → κ) :
    ∀ (w : List (Fin (n - 1) × Bool)) (p : Equiv.Perm (Fin n)),
      ∑ a, ∑ b, (if f a = c ∧ f b = c then crossingAux w p a b else 0) =
        2 * crossingLabelSum (fun x y => if x = c ∧ y = c then (1 : ℤ) else 0) w (f ∘ p)
  | [], p => by simp [crossingAux, crossingLabelSum]
  | l :: w, p => by
    have ih := sum_crossingAux c f w (p * _root_.Braid.BraidGroup.adjSwap n l.1)
    have hlab : f ∘ (p * _root_.Braid.BraidGroup.adjSwap n l.1) = labelBelow l (f ∘ p) := rfl
    rw [hlab] at ih
    have hne : p (BraidGroup.left l.1) ≠ p (BraidGroup.right l.1) := fun h => by
      have := congrArg Fin.val (p.injective h)
      simp [BraidGroup.left, BraidGroup.right] at this
    have h1 := sum_pair (fun a => f a = c) hne (if l.2 then 1 else -1)
    rw [crossingLabelSum, mul_add, ← ih]
    have h2 : ∀ a b, (if f a = c ∧ f b = c then crossingAux (l :: w) p a b else 0) =
        (if f a = c ∧ f b = c then
          (if (a = p (BraidGroup.left l.1) ∧ b = p (BraidGroup.right l.1)) ∨
              (a = p (BraidGroup.right l.1) ∧ b = p (BraidGroup.left l.1)) then
            (if l.2 then 1 else -1) else 0) else 0) +
          if f a = c ∧ f b = c then
            crossingAux w (p * _root_.Braid.BraidGroup.adjSwap n l.1) a b else 0 := fun a b => by
      by_cases h : f a = c ∧ f b = c
      · simp only [if_pos h]
        rfl
      · simp only [if_neg h, add_zero]
    simp only [h2, Finset.sum_add_distrib]
    rw [h1]
    simp only [Function.comp_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- Two positions lie on one component of the closure in one version exactly when they do in the
other. -/
theorem mk_eq_mk_iff (w : BraidWord n) (a b : Fin n) :
    Component.mk w a = Component.mk w b ↔ closedBraidCircle w a = closedBraidCircle w b := by
  rw [closedBraidCircle_eq_iff, ← Equiv.Perm.sameCycle_inv]
  have h : (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ = _root_.Braid.strandPerm w :=
    _root_.Braid.track_perm_eq_strandPerm w
  rw [h]
  exact Quotient.eq

/-- The components of the closure of a braid word in both versions: the numbered circles of the
closed word, and the cycles of its permutation. -/
def closureComponentEquiv (w : BraidWord n) :
    Fin (Kontsevich.ClosedBraid.numCircles w) ≃ Component w :=
  Equiv.ofBijective (fun c => Component.mk w (Kontsevich.ClosedBraid.startPos w c))
    ⟨fun c d h => by
      have h' := (mk_eq_mk_iff w _ _).1 h
      rwa [closedBraidCircle_startPos, closedBraidCircle_startPos] at h',
    fun d => by
      obtain ⟨a, rfl⟩ := Quotient.exists_rep d
      exact ⟨closedBraidCircle w a, (mk_eq_mk_iff w _ a).2 (closedBraidCircle_startPos w _)⟩⟩

/-- The bijection of the components sends the circle through a position to the cycle of this
position. -/
theorem closureComponentEquiv_closedBraidCircle (w : BraidWord n) (a : Fin n) :
    closureComponentEquiv w (closedBraidCircle w a) = Component.mk w a :=
  (mk_eq_mk_iff w _ a).2 (closedBraidCircle_startPos w _)

/-- **The self-writhe of a component of a closed braid is its framing**: the signed number of
crossings of a component of the closed word with itself is the entry of this component on the
diagonal of the official linking matrix of the closure with its blackboard framing. -/
theorem closedBraidSelfWrithe_eq_linkingMatrix (w : BraidWord n)
    (c : Fin (Kontsevich.ClosedBraid.numCircles w)) :
    closedBraidSelfWrithe w c =
      linkingMatrix w (closureComponentEquiv w c) (closureComponentEquiv w c) := by
  have h := sum_crossingAux c (closedBraidCircle w) w 1
  have hP : ∀ a, Component.mk w a = closureComponentEquiv w c ↔ closedBraidCircle w a = c :=
    fun a => by
      rw [← closureComponentEquiv_closedBraidCircle, (closureComponentEquiv w).apply_eq_iff_eq]
  simp only [linkingMatrix, hP, crossing]
  rw [h, Int.mul_ediv_cancel_left _ two_ne_zero]
  rfl

end Published2.Links.Braid

end
