import Canon.Lemmas.Links.Proofs.TensorCategory.PartialTrace
import Canon.Lemmas.Links3.TensorCat.TwoSidedDual
import Canon.Other.Proofs.Lemmas.Category.TwoSidedDual.Basic
import Canon.Published3.TwoSidedDual.Trace

/-!
# Loops and closures for a two-sided dual

Some proofs close a strand labelled `X` with the loops `Canon.TwoSidedDual.loopLeft` and
`Canon.TwoSidedDual.loopRight`, for exact pairings `(X, X')` and `(X', X)` that are given as
instances. Every official two-sided dual `D` of `X` gives such pairings with `X' = D.obj`, and every
two pairings give a two-sided dual. For these the loops are the official traces. In a pivotal
category the closures of one of two strands are the official partial traces, up to an automorphism
of `X` that compares the chosen dual with the pivotal structure, and with the duals of the pivotal
structure all objects are balanced exactly when the category is spherical.

## Main results

* `Published3.Links.TwoSidedTrace.loopLeft_eq_rightTrace`, `loopRight_eq_leftTrace`: the traces.
* `Published3.Links.TwoSidedTrace.closeRight_eq_rightPartialTrace`,
  `closeLeft_eq_leftPartialTrace`: the partial traces, for the duals of the pivotal structure.
* `Published3.Links.TwoSidedTrace.exists_iso_close_eq_partialTrace`: the partial traces, for any
  chosen duals.
* `Published3.Links.TwoSidedTrace.isBalanced_iff`, `forall_isBalanced_iff_isSpherical`: sphericity.
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.TwoSidedTrace

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- The loop at an endomorphism that has the dual strand on the right is the right trace, for every
two-sided dual. -/
theorem loopLeft_eq_rightTrace (D : CategoryTheory.TwoSidedDual X) (f : X ⟶ X) :
    letI := D.leftPairing
    letI := D.rightPairing
    Canon.TwoSidedDual.loopLeft D.obj f = Published3.TwoSidedDual.rightTrace D f :=
  rfl

/-- The loop at an endomorphism that has the dual strand on the left is the left trace, for every
two-sided dual. -/
theorem loopRight_eq_leftTrace (D : CategoryTheory.TwoSidedDual X) (f : X ⟶ X) :
    letI := D.leftPairing
    letI := D.rightPairing
    Canon.TwoSidedDual.loopRight D.obj f = Published3.TwoSidedDual.leftTrace D f :=
  rfl

/-- An object with a two-sided dual is balanced exactly when its two traces agree. -/
theorem isBalanced_iff (D : CategoryTheory.TwoSidedDual X) :
    letI := D.leftPairing
    letI := D.rightPairing
    Canon.TwoSidedDual.IsBalanced X D.obj ↔ ∀ f : X ⟶ X,
      Published3.TwoSidedDual.leftTrace D f = Published3.TwoSidedDual.rightTrace D f :=
  forall_congr' fun _ => eq_comm

/-- Closing the second of two strands on the right is a partial trace over this strand. -/
theorem closeRight_eq_ptrRight (X' : C) [ExactPairing X X'] [ExactPairing X' X] {Y : C}
    (f : Y ⊗ X ⟶ Y ⊗ X) : Canon.TwoSidedDual.closeRight X' f = TensorCat.ptrRight X X' X f := by
  simp only [Canon.TwoSidedDual.closeRight, TensorCat.ptrRight, tensorRightHomEquiv,
    Equiv.coe_fn_mk]
  monoidal

/-- Closing the first of two strands on the left is a partial trace over this strand. -/
theorem closeLeft_eq_ptrLeft (X' : C) [ExactPairing X X'] [ExactPairing X' X] {Y : C}
    (f : X ⊗ Y ⟶ X ⊗ Y) : Canon.TwoSidedDual.closeLeft X' f = TensorCat.ptrLeft X X' X f := by
  simp only [Canon.TwoSidedDual.closeLeft, TensorCat.ptrLeft, tensorLeftHomEquiv, Equiv.coe_fn_mk]
  monoidal

section Pivotal

variable [LeftRigidCategory C] [PivotalCategory C]

/-- Closing the second of two strands on the right, with the dual of the pivotal structure, is the
official right partial trace. -/
theorem closeRight_eq_rightPartialTrace {Y : C} (f : Y ⊗ X ⟶ Y ⊗ X) :
    letI := (TwoSidedDual.ofLeftPivotal X).rightPairing
    letI := (TwoSidedDual.ofLeftPivotal X).leftPairing
    Canon.TwoSidedDual.closeRight (TwoSidedDual.ofLeftPivotal X).obj f =
      PivotalCategory.rightPartialTrace X f := by
  let _ := (TwoSidedDual.ofLeftPivotal X).rightPairing
  let _ := (TwoSidedDual.ofLeftPivotal X).leftPairing
  exact (closeRight_eq_ptrRight _ f).trans
    (Published.Links.LinearPartialTrace.ptrRight_leftDual X f)

/-- Closing the first of two strands on the left, with the dual of the pivotal structure, is the
official left partial trace. -/
theorem closeLeft_eq_leftPartialTrace {Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) :
    letI := (TwoSidedDual.ofLeftPivotal X).rightPairing
    letI := (TwoSidedDual.ofLeftPivotal X).leftPairing
    Canon.TwoSidedDual.closeLeft (TwoSidedDual.ofLeftPivotal X).obj f =
      PivotalCategory.leftPartialTrace X f := by
  let _ := (TwoSidedDual.ofLeftPivotal X).rightPairing
  let _ := (TwoSidedDual.ofLeftPivotal X).leftPairing
  exact (closeLeft_eq_ptrLeft _ f).trans (Published.Links.LinearPartialTrace.ptrLeft_leftDual X f)

/-- Closing a strand labelled `X` with any chosen dual `X'` is the official partial trace after an
automorphism of `X`, which does not depend on the other strand. -/
theorem exists_iso_close_eq_partialTrace (X' : C) [ExactPairing X X'] [ExactPairing X' X] :
    ∃ e : X ≅ X,
      (∀ (Y : C) (f : Y ⊗ X ⟶ Y ⊗ X), Canon.TwoSidedDual.closeRight X' f =
        PivotalCategory.rightPartialTrace X (f ≫ Y ◁ e.hom)) ∧
      ∀ (Y : C) (f : X ⊗ Y ⟶ X ⊗ Y), Canon.TwoSidedDual.closeLeft X' f =
        PivotalCategory.leftPartialTrace X (e.inv ▷ Y ≫ f) := by
  obtain ⟨e, hr, hl⟩ :=
    Published.Links.LinearPartialTrace.exists_iso_ptr_eq_partialTrace X X' X
  exact ⟨e, fun Y f => (closeRight_eq_ptrRight X' f).trans (hr Y Y f),
    fun Y f => (closeLeft_eq_ptrLeft X' f).trans (hl Y Y f)⟩

/-- With the duals of the pivotal structure all objects are balanced exactly when the category is
spherical. -/
theorem forall_isBalanced_iff_isSpherical :
    (∀ X : C, letI := (TwoSidedDual.ofLeftPivotal X).leftPairing
      letI := (TwoSidedDual.ofLeftPivotal X).rightPairing
      Canon.TwoSidedDual.IsBalanced X (TwoSidedDual.ofLeftPivotal X).obj) ↔
        PivotalCategory.IsSpherical C := by
  have hl {X : C} (f : X ⟶ X) : TwoSidedDual.leftTrace (TwoSidedDual.ofLeftPivotal X) f =
      PivotalCategory.leftTrace f := by
    rw [PivotalCategory.leftTrace, whiskerLeft_comp, Category.assoc]
    rfl
  have hr {X : C} (f : X ⟶ X) : TwoSidedDual.rightTrace (TwoSidedDual.ofLeftPivotal X) f =
      PivotalCategory.rightTrace f := by
    rw [PivotalCategory.rightTrace, comp_whiskerRight, Category.assoc]
    exact Category.assoc _ _ _
  refine (forall_congr' fun X => isBalanced_iff (TwoSidedDual.ofLeftPivotal X)).trans
    ⟨fun h => ⟨fun {X} f => ?_⟩, fun h X f => ?_⟩
  · rw [← hl, ← hr]
    exact h X f
  · rw [hl, hr]
    exact h.leftTrace_eq_rightTrace f

end Pivotal

end Published3.Links.TwoSidedTrace
