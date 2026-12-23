import Canon.Lemmas.DerivedGeometry.BaseChange.Dictionary
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts

/-!
# Values of sections at dg points

The section of a quasi-coherent sheaf takes at a dg point the evaluation of the sheaf there.

## Main results

* `DerivedGeometry.Prestack.moduleFibreIso_inv_underlyingEvaluation`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

/-- **The evaluation of a sheaf at a dg point is the value of its section there.** -/
theorem moduleFibreIso_inv_underlyingEvaluation {k : Type u} [Field k] [CharZero k]
    {Y : Prestack k} (M : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ((moduleFibreIso ((dgPoints.algebra Y).app _ y)).inv.app _
        ((underlyingEvaluation Y y).app _ M)).1 =
      (pointsSectionFamily Y).app _
        (y, (sectionsIso (isCoCartesianFibration_moduleFamilyProj k) Y).inv.app _ M) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (sectionsIso_hom_comp_underlyingEvaluation (isCoCartesianFibration_moduleFamilyProj k) Y y)
      (op ⦋0⦌)) ((sectionsIso (isCoCartesianFibration_moduleFamilyProj k) Y).inv.app _ M)
  simp only [NatTrans.comp_app_apply, Iso.inv_hom_id_app_apply] at h
  refine h.trans (congrArg (fun z => (pointsSectionFamily Y).app _ z) (Prod.ext ?_ rfl))
  exact const_app_zero (X := MarkedPair.sectionsOver (moduleOneProj k) (dgPoints.algebra Y)) y _

end DerivedGeometry.Prestack
