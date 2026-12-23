import Canon.InfinityCat.RightAdjointValueAt
import Canon.Lemmas.InfinityCat.ConstantCechNerve
import Canon.Lemmas.InfinityCat.OverSliceRightFibration
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeArrows

/-!
# The value of the right adjoint of an identity

In a quasicategory every object is the value at itself of a right adjoint of the identity: the
identity edge is final in the slice over it.

## Main results

* `InfinityCat.isRightAdjointValueAt_id`
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- An object is the value at itself of a right adjoint of the identity. -/
theorem isRightAdjointValueAt_id {D : SSet.{u}} [Quasicategory D] (d : D _⦋0⦌) :
    IsRightAdjointValueAt (𝟙 D) d d := by
  have h : D.δ 0 (D.σ 0 d) = d := (Edge.id d).tgt_eq
  let t := altSliceOver.forget (SSet.yonedaEquiv.symm d)
  have := overObjects.quasicategory (𝟙 D) d
  let p : overObjects (𝟙 D) d ⟶ altSliceOver (SSet.yonedaEquiv.symm d) := Limits.pullback.snd _ _
  have : IsIso p := inferInstanceAs (IsIso (Limits.pullback.snd (𝟙 D) t))
  refine ⟨(inv p).app _ (altSliceOver.coneVertex d (D.σ 0 d) h),
    (isStronglyFinal_iff_isHomTerminal _).1
      (InfinityCat.IsStronglyFinal.app_of_isIso (φ := inv p) (isStronglyFinal_coneVertex_id d h)),
    ?_⟩
  have hb : inv p ≫ overObjects.base (𝟙 D) d = t := by
    rw [IsIso.inv_comp_eq, ← Category.comp_id (overObjects.base _ _)]
    exact Limits.pullback.condition
  rw [← NatTrans.comp_app_apply, hb]
  exact (altSliceOver.forget_app_coneVertex _ _ _).trans (Edge.id d).src_eq

end InfinityCat
