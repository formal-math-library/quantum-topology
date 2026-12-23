import Canon.DerivedGeometry.SurfaceTFT.Proofs.PerfectBase
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.GeometryBaseChange

/-!
# Maps from affine schemes to prestacks with affine diagonal

Let `Y` be a prestack with affine diagonal over a commutative ring and `p : U ⟶ Y` a map from an
affine one, that is, one with a strongly initial point.  Then the fibre product of `p` with an
affine scheme over `Y` is affine, so `p` has perfect fibres.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 3.2.

## Main results

* `FurtherTheorems.PerfectTransforms.isAffineMorphism_proj_of_isStronglyInitial`: `p` is affine.
* `FurtherTheorems.PerfectTransforms.isPerfectQC_fibreProduct_of_hasAffineDiagonal`: perfect fibres.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open InfinityCat.SymmetricMonoidalInfinityCategory

namespace FurtherTheorems.PerfectTransforms

/-- An affine map to a quasicategory with a strongly initial vertex has such a vertex in its
source. -/
theorem exists_isStronglyInitial_of_isAffineMorphism {X Y : SSet.{u}} [Quasicategory Y]
    {f : X ⟶ Y} (hf : IsAffineMorphism f) {y : Y _⦋0⦌} (hy : IsStronglyInitial y) :
    ∃ x : X _⦋0⦌, IsStronglyInitial x := by
  obtain ⟨v, hv⟩ := hf.exists_isStronglyInitial_pullback
    (MorphismProperty.id_mem SSet.leftHornInclusions.{u}.rlp Y) hy
  exact ⟨_, (isStronglyInitial_app_iff_of_isIso (Limits.pullback.snd (𝟙 Y) f) v).2 hv⟩

variable {k : Type u} [CommRing k]

/-- A prestack with a strongly initial point is a perfect stack. -/
theorem isPerfectQC_of_isStronglyInitial {U : Prestack k} {o : U.points _⦋0⦌}
    (ho : IsStronglyInitial o) : IsPerfectQC U :=
  let ⟨_, ha⟩ := exists_isPointwiseEquivalence_spec ho
  isPerfectQC_of_isPointwiseEquivalence ha (FieldTheoryResults.SurfaceTFT.isPerfectQC_spec _)

variable {U Y : Prestack k} (hY : HasAffineDiagonal Y.proj) {o : U.points _⦋0⦌}
  (ho : IsStronglyInitial o) (p : U ⟶ Y)

include hY ho

/-- **A map from an affine to a prestack with affine diagonal is affine.** -/
theorem isAffineMorphism_proj_of_isStronglyInitial :
    IsAffineMorphism (Hom.points (pathReplacement.proj p)) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  have := pointSlice.quasicategory_base U
  have := pointSlice.quasicategory_base (pathReplacement p)
  obtain ⟨v, hv⟩ := (exists_isStronglyInitial_iff_of_isEquivalence
    (isEquivalence_of_trivialFibration (Hom.points (fibreProduct.snd (𝟙 Y) p)) fun _ =>
      pathReplacement.trivialFibrations_points_snd p _
        (MorphismProperty.monomorphisms.infer_property _))).2 ⟨o, ho⟩
  exact isAffineMorphism_of_affine_slice (pathReplacement.leftFibrations_points p) hv
    (isAffineMorphism_forget_of_hasAffineDiagonal Y.property hY
      animatedAlgebras.exists_isStronglyInitial_slices _)

/-- **A map from an affine to a prestack with affine diagonal has perfect fibres.** -/
theorem isPerfectQC_fibreProduct_of_hasAffineDiagonal (A : (animatedAlgebras k) _⦋0⦌)
    (u : Spec A ⟶ Y) : IsPerfectQC (fibreProduct u p) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base (Spec A)
  obtain ⟨x, hx⟩ := exists_isStronglyInitial_of_isAffineMorphism
    ((isAffineMorphism_proj_of_isStronglyInitial hY ho p).of_isPullback_over
      (pathReplacement.leftFibrations_points p) Y.property
      (by rw [Hom.points_proj u]; exact (Spec A).property)
      (isPullback_points_toPathReplacement u p))
    (AffineOpenPoints.isStronglyInitial_identityPoint A)
  exact isPerfectQC_of_isStronglyInitial hx

end FurtherTheorems.PerfectTransforms
