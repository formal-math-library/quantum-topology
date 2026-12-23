import Canon.Bridge.Proofs.Heegaard.Stable.Bend
import Canon.Bridge.Proofs.Surface.CutSystem.Reduce
import Canon.Bridge.Proofs.Surface.CutSystem.Resolution

/-!
# Curves that cross once, after a diffeomorphism

Two curves whose point sets are the images of those of two curves that cross once, transversally,
under a diffeomorphism of surfaces cross once, transversally.

## Main results

* `FurtherProofs.DInvariant.SmallFacts.meetsOnce_of_image`: the images.
-/

open Set

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.SmallFacts

/-- Images of curves that cross once cross once. -/
theorem meetsOnce_of_image {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {F' : Type} [TopologicalSpace F']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F'] [IsManifold (𝓡 2) ∞ F'] [T2Space F']
    {γ δ : Canon.SimpleClosedCurve (𝓡 2) F} (h : γ.MeetsOnce δ) (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F')
    {γ' δ' : Canon.SimpleClosedCurve (𝓡 2) F'} (hγ : γ'.range = φ '' γ.range)
    (hδ : δ'.range = φ '' δ.range) : γ'.MeetsOnce δ' := by
  refine ⟨Canon.SimpleClosedCurve.IsTransverse.of_range_eq (γ := γ.mapDiffeomorph φ)
    (δ := δ.mapDiffeomorph φ) (fun s t hst => ?_) (hγ.trans (γ.range_map _ _ _).symm)
    (hδ.trans (δ.range_map _ _ _).symm), ?_⟩
  · have hp : γ s = δ t := φ.injective hst
    have hv : ∀ (c : Canon.SimpleClosedCurve (𝓡 2) F) (u : ℝ), (c.mapDiffeomorph φ).velocity u =
        φ.mfderivToContinuousLinearEquiv (by simp) (c u) (c.velocity u) := fun c u =>
      DFunLike.congr_fun (mfderiv_comp u (φ.contMDiff.mdifferentiableAt (by simp))
        (c.contMDiff_toFun.mdifferentiableAt (by simp))) (1 : ℝ)
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (φ.mfderivToContinuousLinearEquiv (by simp) (γ s)).toLinearEquiv.toLinearMap
    have hL : LinearMap.range L = ⊤ :=
      LinearEquiv.range (φ.mfderivToContinuousLinearEquiv (by simp) (γ s)).toLinearEquiv
    rw [hv, hv, ← hp, ← hL, ← Submodule.map_top, ← h.1 s t hp, Submodule.map_span, image_pair]
    rfl
  · have hi : Function.Injective φ := φ.injective
    rw [hγ, hδ, ← image_inter hi, ncard_image_of_injective _ hi, h.2]

end FurtherProofs.DInvariant.SmallFacts
