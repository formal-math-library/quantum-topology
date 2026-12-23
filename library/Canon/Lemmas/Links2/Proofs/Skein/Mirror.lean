import Canon.Lemmas.Skein.MirrorSemilinear
import Canon.Published2.SkeinReversal

/-!
# The skein module of the manifold with the opposite orientation

The proofs identify the skein module of a manifold with the opposite orientation with that of the
manifold, along an isomorphism of the coefficients that exchanges `A` and `A⁻¹`.  This is the
official map of skein modules for the identity of the manifold, an embedding which reverses the
orientation.

## Main result

* `Published2.Links.SkeinMirror.mirrorEquiv_eq_map`
-/

open scoped Manifold ContDiff
open Skein

namespace Published2.Links.SkeinMirror

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M)

/-- The identity reverses the orientation when one of the two orientations is the opposite one. -/
theorem reverses_id : (-o).Reverses o id :=
  Manifold.Orientation.Preserves.id (-o)

/-- **The opposite orientation**: the equivalence of the proofs is the official map of the identity,
for all coefficients. -/
theorem mirrorEquiv_eq_map [T2Space M] {R R' : Type*} [CommRing R] [CommRing R'] {A : Rˣ}
    {A' : R'ˣ} {σ : R →+* R'} {σ' : R' →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (hA : σ ((A⁻¹ : Rˣ) : R) = (A' : R')) :
    (SkeinModule.mirrorEquiv o σ hA).toLinearMap = SkeinReversal.map (-o) o σ hA id := by
  have h : (SkeinModule.mirrorEquiv o σ hA).symm.toLinearMap.comp
      (SkeinReversal.map (-o) o σ hA id) = LinearMap.id := by
    refine SkeinModule.hom_ext (-o) R A fun L => ?_
    refine (congrArg (SkeinModule.mirrorEquiv o σ hA).symm ((SkeinReversal.map_mk hA
      contMDiff_id Function.injective_id (reverses_id o) L).trans
        (congrArg (SkeinModule.mk o R' A') L.map_id))).trans ?_
    exact SkeinModule.mirrorEquiv_symm_mk o hA L
  exact LinearMap.ext fun x => ((LinearEquiv.symm_apply_eq _).1 (LinearMap.congr_fun h x)).symm

end Published2.Links.SkeinMirror
