import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectInvariance
import Canon.Bridge.Proofs.InfinityCat.Presheaves.FibrewiseOver
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductSquares
import Canon.Lemmas.DerivedGeometry.IndProper.StrictSquares
import Canon.Lemmas.DerivedGeometry.PullbackOfEquivalence
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.TensorColimits

/-!
# Perfect fibres over affine schemes, over any commutative ring

A prestack over a commutative ring with a strongly initial point is the spectrum of the algebra of
that point.  So a map whose fibre products with spectra are perfect stacks has perfect fibre
products with all prestacks that have a strongly initial point, such as the slices of the target.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 3.2.

## Main results

* `FurtherTheorems.PerfectTransforms.isEquivalence_qcPullback`: pointwise equivalences.
* `FurtherTheorems.PerfectTransforms.exists_isPointwiseEquivalence_spec`: spectra.
* `FurtherTheorems.PerfectTransforms.isPerfectQC_fibreProduct_of_isStronglyInitial`: the statement.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace FurtherTheorems.PerfectTransforms

variable {k : Type u} [CommRing k]

/-- Pullback of sheaves along a pointwise equivalence of prestacks is an equivalence. -/
theorem isEquivalence_qcPullback {U V : Prestack k} {e : U ⟶ V} (he : IsPointwiseEquivalence e) :
    InfinityCat.IsEquivalence
      (InfinityCat.underlyingMap (qcPullback e) (qcPullback_proj e)) := by
  have := (isCoCartesianFamily_simplicialModuleFamilyProj k).1.1
  have : SSet.Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := quasicategory_tensor
    (X := (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}))
    (Y := InfinityCat.NFin.{u + 1})
  have : SSet.Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  exact isEquivalence_underlyingMap_qcPullback e he

/-- A prestack with a strongly initial point is the spectrum of the algebra of that point. -/
theorem exists_isPointwiseEquivalence_spec {U : Prestack k} {y : U.points _⦋0⦌}
    (hy : IsStronglyInitial y) :
    ∃ a : Spec (U.proj.app _ y) ⟶ U, IsPointwiseEquivalence a := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨g, hg, hgy⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial U.property
    (Spec (U.proj.app _ y)).proj (AffineOpenPoints.isStronglyInitial_identityPoint _) y
    (Spec.proj_identityPoint _).symm
  let a : Spec (U.proj.app _ y) ⟶ U := ObjectProperty.homMk (Over.homMk g hg)
  exact ⟨a, fun B => isWeakEquivalence_fibre_of_isEquivalence a
    (SSet.leftFibrations.isEquivalence_of_isStronglyInitial (Spec _).property U.property g hg
      (AffineOpenPoints.isStronglyInitial_identityPoint _) (by rw [hgy]; exact hy)) B⟩

/-- Perfection passes along pointwise equivalences of prestacks. -/
theorem isPerfectQC_of_isPointwiseEquivalence {U V : Prestack k} {e : U ⟶ V}
    (he : IsPointwiseEquivalence e) (hU : IsPerfectQC U) : IsPerfectQC V :=
  have := animatedAlgebras.quasicategory k
  (IsPerfectQC.iff_of_isEquivalenceOver
    isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj e
    (SSet.leftFibrations.isEquivalenceOver_of_fibrewise U.property V.property (Hom.points e)
      (Hom.points_proj e) he)).1 hU

/-- **Perfect fibres over spectra give perfect fibres over all prestacks with a strongly initial
point.** -/
theorem isPerfectQC_fibreProduct_of_isStronglyInitial {X Y : Prestack k} (f : X ⟶ Y)
    (hf : ∀ (A : (animatedAlgebras k) _⦋0⦌) (u : Spec A ⟶ Y), IsPerfectQC (fibreProduct u f))
    {U : Prestack k} (u : U ⟶ Y) {y : U.points _⦋0⦌} (hy : IsStronglyInitial y) :
    IsPerfectQC (fibreProduct u f) := by
  obtain ⟨a, ha⟩ := exists_isPointwiseEquivalence_spec hy
  refine isPerfectQC_of_isPointwiseEquivalence
    (e := fibreProduct.mapLeft (g := f) (f := a ≫ u) a rfl) ?_ (hf _ (a ≫ u))
  have h := (fibreProduct.isPullback_fst_mapLeft a u f).flip
  have e := (isPointwiseEquivalence_lift_left (fibreProduct.leftFibrations_fst u f) h
    (fibreProduct.mapLeft_fst a rfl)).comp
      (isPointwiseEquivalence_of_rlp (ha.rlp_monomorphisms_fst (fibreProduct.fst u f)))
  rwa [fibreProduct.lift_fst] at e

end FurtherTheorems.PerfectTransforms
