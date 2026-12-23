import Canon.Bridge.Proofs.InfinityCat.LinearTransform.LeftTensored
import Canon.Lemmas.LanglandsStatement.RankOne.ImageExists

/-!
# The sheaf of an object tensored over the point, as a functor

The objects over the empty family of the quasi-coherent sheaves on a prestack, tensored over
`QCoh(pt)`, form an infinity-category equivalent to that of sheaves, by taking the sheaf.

## Main definitions

* `DerivedGeometry.Prestack.sheafFunctor Y`: the functor to `QCoh(Y)`.

## Main results

* `DerivedGeometry.Prestack.isEquivalence_sheafFunctor`: it is an equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The sheaf, as a functor from the objects over the empty family to `QCoh(Y)`. -/
def sheafFunctor (Y : Prestack k) :
    (tensoredUnderlying (associativeMonoidal (pointMonoidal k)) (tensoredQCohAlgebra Y) :
        SSet.{u + 1}) ⟶
      (QCoh Y : SSet.{u + 1}) :=
  Subcomplex.lift ((tensoredUnderlying (associativeMonoidal (pointMonoidal k))
      (tensoredQCohAlgebra Y)).ι ≫
    tensoredQCoh.sheaf Y) (range_sheaf_le Y)

/-- **Taking the sheaf is an equivalence.** -/
theorem isEquivalence_sheafFunctor (Y : Prestack k) :
    InfinityCat.IsEquivalence (sheafFunctor Y) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := isSymmetricMonoidal_qcohProj hq Y
  have := isSymmetricMonoidal_qcohProj hq (point k)
  have hp := InfinityCat.isDeltaMonoidal_associativeMonoidal (qcohProj (point k))
  have hY := InfinityCat.isDeltaMonoidal_associativeMonoidal (qcohProj Y)
  have hf := isMonoidalFunctor_monoidalPullback hq (toPoint Y)
  have := hp.isCoCartesianFibration.1
  have := hY.isCoCartesianFibration.1
  have : InnerFibration (tensoredQCohAlgebra Y ≫ associativeMonoidal (pointMonoidal k)) :=
    (hf.isCoCartesianFibration_module hp.isCoCartesianFibration hY.isCoCartesianFibration).1
  have : Quasicategory (tensoredUnderlying (associativeMonoidal (pointMonoidal k))
      (tensoredQCohAlgebra Y) :
      SSet.{u + 1}) := quasicategory_fibre _ _
  have : Quasicategory (fibre (associativeMonoidal (qcohProj Y)) (NDelta.corolla.{u + 1} 1) :
      SSet.{u + 1}) := quasicategory_fibre _ _
  let S : (tensoredUnderlying (associativeMonoidal (pointMonoidal k)) (tensoredQCohAlgebra Y) :
      SSet.{u + 1}) ⟶
      fibre (associativeMonoidal (qcohProj Y)) (NDelta.corolla 1) :=
    leftModuleOfFunctor.fibreSource hf.1 0
  have hS : InfinityCat.IsEquivalence S := (isEquivalence_iff_isCategoricalEquivalence _).2
    (leftModuleOfFunctor.isCategoricalEquivalence_fibreSource_zero hp hY hf)
  let A : (fibre (associativeMonoidal (qcohProj Y)) (NDelta.corolla.{u + 1} 1) :
      SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1}) := associativeUnderlying (qcohProj Y)
  have hA : IsIso A := isIso_associativeUnderlying (qcohProj Y)
  rw [show sheafFunctor Y = S ≫ A from (cancel_mono (QCoh Y).ι).1 rfl]
  exact hS.comp (isEquivalence_of_isIso A)

end DerivedGeometry.Prestack

end
