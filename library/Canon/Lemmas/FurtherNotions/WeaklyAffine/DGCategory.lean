import Canon.DerivedGeometry.ExteriorProduct
import Canon.Lemmas.DerivedGeometry.QCohPullbackColimits
import Canon.Lemmas.InfinityCat.FamilyTransportUnique
import Canon.Lemmas.FurtherNotions.SelfModule.EquivalentSquare
import Canon.Lemmas.FurtherNotions.SelfModule.Sheaves

/-!
# Sheaves as the DG category of modules

Let a prestack have a strongly initial dg point, as an affine prestack has, with algebra `R`.
Evaluation there is an equivalence from the sheaves to the modules over `R`, and pullback from the
point becomes the base change of complexes to `R`.  So the sheaves are the DG category of modules
over `R`.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.1.

## Main results

* `FurtherNotions.isDGCategoryByBaseChange_sheaves`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  DerivedGeometry DerivedGeometry.Prestack

namespace FurtherNotions

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [CommRing k]

/-- The ground ring is a strongly initial dg point of the point. -/
theorem isStronglyInitial_groundPoint : IsStronglyInitial (groundPoint k) :=
  (isStronglyInitial_dgPoint_iff _ trivialFibrations_point _).1 (isStronglyInitial_groundSemifree k)

/-- **The sheaves on a prestack with a strongly initial dg point are the DG category of modules**
over its algebra. -/
theorem isDGCategoryByBaseChange_sheaves [Algebra ℚ k] {Y : Prestack k}
    [Quasicategory (QCoh Y : SSet.{u + 1})]
    (hY : InfinityCat.IsPresentable.{u} (QCoh Y : SSet.{u + 1}))
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y) :
    IsDGCategoryByBaseChange ((dgPoints.algebra Y).app _ y)
      (Over.mk (lift (sheafBase Y) (sheafScalars Y ≫ evaluation (point k) (groundPoint k)))) := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hv : IsSymmetricMonoidal (modProj ((dgPoints.algebra Y).app _ y)) := by
    obtain ⟨R, hR⟩ := CoherentNerve.exists_eq_vertexOf ((dgPoints.algebra Y).app _ y)
    exact hR ▸ isSymmetricMonoidal_modProj R
  have : Quasicategory (fibre (moduleFamilyToAlgebra k) ((dgPoints.algebra Y).app _ y) :
      SSet.{u + 1}) := Operators.quasicategory_total ⟨_, modProj _, hv⟩
  obtain ⟨ε⟩ := isStronglyInitial_groundPoint (k := k) |>.nonempty_edge
    ((dgPointsMap (toPoint Y)).app _ y)
  let e : SSet.Edge (algebraVertex (groundSemifree k)) ((dgPoints.algebra Y).app _ y) :=
    ε.map (dgPoints.algebra (point k))
  obtain ⟨_, F, h₁, h₂, h₀, hF, hc⟩ := hM.exists_fibre_transport e
  obtain ⟨hFa, hFm⟩ := IsCoCartesianFibration.isAssociatedFunctor_isSymMonFunctor_of_transport
    hM h₁ h₂ h₀ hF hc
  have hPE := hM.areNaturallyEquivalentOver_eval_edge ε (f := e) rfl hFa hFm
    (E := evaluation (point k) (groundPoint k))
    (E' := Prestack.pullback (toPoint Y) ≫ evaluation Y y) (Subcomplex.lift_ι _ _)
    ((Category.assoc _ _ _).trans ((pullback_evaluation_ι (toPoint Y) y).trans
      (Subcomplex.lift_ι _ _)))
  obtain ⟨G, hG⟩ := exists_isEquivalenceOver_of_square (isSymmetricMonoidal_qcohProj hq (point k))
    (isSymmetricMonoidal_modProj (groundSemifree k)) (isSymmetricMonoidal_qcohProj hq Y) hv
    (isSymMonFunctor_pullback hq (toPoint Y)) hFm (isSymMonFunctor_evaluation hq Y y)
    (rlp_evaluation_of_isStronglyInitial hq.1 _ hy)
    (isSymMonFunctor_evaluation hq _ (groundPoint k))
    (rlp_evaluation_of_isStronglyInitial hq.1 _ (isStronglyInitial_groundPoint (k := k)))
    hPE.areNaturallyEquivalent.symm
  exact ⟨by simpa using isDGCategory_sheafModule hY, e, F, G, hFa, hFm, hG⟩

end FurtherNotions
