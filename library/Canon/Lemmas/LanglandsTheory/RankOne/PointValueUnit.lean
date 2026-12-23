import Canon.DerivedGeometry.ExteriorProduct
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.NegatedSheavesEdge
import Canon.Lemmas.DerivedGeometry.PerfectStacks.HomotopyCriterion
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.Operators.TensorIso
import Canon.Lemmas.LanglandsSpectral.SL.ColourCouniversal

/-!
# The structure sheaf on the point and its value

The sheaves on a prestack form a quasicategory, the structure sheaf is neutral for their tensor
product and has the algebra of a dg point as its value there, and on the point taking the value
at the ground point is an equivalence.  These use nothing of the rank-one transform.

## Main results

* `LanglandsTheory.RankOne.quasicategory_sheaves`: sheaves form a quasicategory.
* `LanglandsTheory.RankOne.pointValue_app_structureSheaf`: the value of the structure sheaf.
* `LanglandsTheory.RankOne.isEquivalence_pointValue_groundPoint`: values on the point.
* `LanglandsTheory.RankOne.isTensorOf_structureSheaf_pair`: `O ⊗ x ≅ x`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet InfinityCat
open InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory.RankOne

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The sheaves on a prestack form a quasicategory. -/
theorem quasicategory_sheaves (Y : Prestack k) : Quasicategory (QCoh Y : SSet.{u + 1}) := by
  have := quasicategory_dgAlgebra k
  have := (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
    Y).isCoCartesianFibration.1
  exact quasicategory_fibre (qcohProj Y) _

/-- The value of the structure sheaf at a dg point is the algebra of the point. -/
theorem pointValue_app_structureSheaf {Y : Prestack k}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) :
    (pointValue hy).app _ (structureSheaf Y) =
      moduleObject R (SemifreeModule.unit R.1.obj) := by
  refine Subtype.ext (Subtype.ext ?_)
  change ((pointValue hy ≫ moduleCategoryIncl R).app _ (structureSheaf Y)) = _
  rw [pointValue_incl]
  have h : (qcohFamily Y).app _ (y, structureSheaf Y) =
      (sectionMap Y (structureSheaf Y)).app _ y := by
    rw [sectionMap_eq_qcohFamily]
    exact congrArg ((qcohFamily Y).app (op ⦋0⦌))
      (Prod.ext rfl (InfinityCat.const_app_vertex _ y).symm)
  refine Eq.trans ?_ (((evaluation_eq_section Y y (structureSheaf Y).1).symm.trans
    (evaluation_structureSheaf Y y)).trans ?_)
  · exact Eq.trans (congrArg ((qcohFamily Y).app (op ⦋0⦌)) (show
      ((SSet.const y : (QCoh Y : SSet.{u + 1}) ⟶ _).app _ (structureSheaf Y),
        structureSheaf Y) = (y, structureSheaf Y) from
      Prod.ext (InfinityCat.const_app_vertex _ _) rfl)) h
  · rw [hy, unitSection_algebraVertex]
    rfl

/-- The value at the ground point of the point is an equivalence. -/
theorem isEquivalence_pointValue_groundPoint :
    InfinityCat.IsEquivalence (pointValue (rfl : (dgPoints.algebra (point k)).app _
      (groundPoint k) = algebraVertex (groundSemifree k))) :=
  isEquivalence_pointValue (isCoCartesianFibration_moduleFamilyProj k) _
    ((isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point (groundPoint k)).1
      (isStronglyInitial_groundSemifree k))

/-- **The structure sheaf is neutral**: `O ⊗ x ≅ x`. -/
theorem isTensorOf_structureSheaf_pair {Y : Prestack k} (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    InfinityCat.IsTensorOf (qcohProj Y) ![(structureSheaf Y).1, x.1] x.1 := by
  have := quasicategory_dgAlgebra k
  let C := PerfectStacks.qcohTensorCategory Y
    (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y)
  obtain ⟨e, he, hc, h0⟩ := id (isUnitVertex_structureSheaf Y)
  obtain ⟨j⟩ := LanglandsSpectral.nonempty_iso_tensorUnit_of_coCartesian (C := C)
    (t := structureSheaf Y) (Edge.mk e rfl h0) he hc
  exact isTensorOf_pair_iff.2 ⟨(λ_ _).symm ≪≫ whiskerRightIso j.symm _⟩

end LanglandsTheory.RankOne

end
