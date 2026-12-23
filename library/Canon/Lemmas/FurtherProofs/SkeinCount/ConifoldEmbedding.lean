/-
Embeddings onto the resolved conifold.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldStructures

/-!
# Embeddings onto the resolved conifold

A manifold that is embedded onto the resolved conifold has dimension six, and its embedding is
proper.

## Main results

* `SkeinCount.finrank_eq_six`
* `SkeinCount.isProperMap_of_isSmoothEmbedding`
-/

open ConifoldTransition Manifold Set SkeinCount.ConifoldProduct
open scoped ContDiff

noncomputable section

namespace SkeinCount

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {e : X → Coord} (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e)
  (hr : range e = resolvedConifold)

include he hr

/-- Embeddings onto the resolved conifold are proper. -/
theorem isProperMap_of_isSmoothEmbedding : IsProperMap e := by
  have hc := he.isEmbedding.continuous
  refine isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK => ?_⟩
  obtain ⟨r, hr'⟩ := hK.isBounded.subset_closedBall 0
  exact (isCompact_preimage_closedBall he hr r).of_isClosed_subset (hK.isClosed.preimage hc)
    (preimage_mono hr')

/-- The resolved conifold has dimension six. -/
theorem finrank_eq_six [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] :
    Module.finrank ℝ E = 6 := by
  obtain ⟨x, hx⟩ := hr.ge (north_mem 0)
  obtain ⟨y, hy⟩ := range_embed.ge (north_mem 0)
  have h1 := range_mfderiv_eq he hr x
  rw [hx, ← hy, ← range_mfderiv_eq isSmoothEmbedding_embed range_embed y] at h1
  have h2 : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) :=
    ((LinearEquiv.ofInjective (show E →ₗ[ℝ] Coord from
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x).toLinearMap)
        (he.isImmersion.injective_mfderiv (by simp) x)).trans
      ((LinearEquiv.ofEq _ _ (SetLike.coe_injective h1)).trans
        (LinearEquiv.ofInjective (show EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ) →ₗ[ℝ] Coord from
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) 𝓘(ℝ, Coord) embed y).toLinearMap)
            (injective_mfderiv_embed y)).symm)).finrank_eq
  rw [h2]
  simp [Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex]

end SkeinCount

end
