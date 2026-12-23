/-
The Lagrangian of a knot is a Lagrangian submanifold of the resolved conifold.
-/
import Canon.Geometry.Manifold.Symplectic.Tame
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Lagrangian

/-!
# The Lagrangian of a knot as a Lagrangian submanifold

The resolved conifold has dimension six, twice that of the Lagrangian of a knot, so this closed
submanifold is Lagrangian for the symplectic form that vanishes on it.

## Main results

* `FurtherProofs.OoguriVafa.finrank_eq_six`: the dimension of the resolved conifold.
* `FurtherProofs.OoguriVafa.isLagrangianEmbedding_of_isKnotLagrangian`: the Lagrangian of a knot.
-/

open ConifoldTransition Homfly Manifold Module Set SkeinCount SkeinCount.ConifoldProduct
open scoped ContDiff

namespace FurtherProofs.OoguriVafa

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}

/-- The resolved conifold has dimension six. -/
theorem finrank_eq_six (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e)
    (hr : range e = resolvedConifold) : finrank ℝ E = 6 := by
  obtain ⟨x, hx⟩ := hr.ge (north_mem 0)
  obtain ⟨y, hy⟩ := range_embed.ge (north_mem 0)
  have h1 := range_mfderiv_eq he hr x
  rw [hx, ← hy, ← range_mfderiv_eq isSmoothEmbedding_embed range_embed y] at h1
  have h2 : finrank ℝ E = finrank ℝ (EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) :=
    ((LinearEquiv.ofInjective (show E →ₗ[ℝ] Coord from
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x).toLinearMap)
        (he.isImmersion.injective_mfderiv (by simp) x)).trans
      ((LinearEquiv.ofEq _ _ (SetLike.coe_injective h1)).trans
        (LinearEquiv.ofInjective (show EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ) →ₗ[ℝ] Coord from
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) 𝓘(ℝ, Coord) embed y).toLinearMap)
            (injective_mfderiv_embed y)).symm)).finrank_eq
  rw [h2]
  simp [finrank_prod, finrank_pi_fintype, Complex.finrank_real_complex]

/-- **The Lagrangian of a knot is a Lagrangian submanifold** of the resolved conifold. -/
theorem isLagrangianEmbedding_of_isKnotLagrangian {η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}
    {σ : SymplecticForm 𝓘(ℝ, E) X} (hX : IsResolvedConifold η e σ)
    {γ w : ℝ → EuclideanSpace ℝ (Fin 4)} {i : SkeinCount.thickening Annulus.region → X}
    (hi : IsKnotLagrangian η γ w (e ∘ i)) : σ.IsLagrangianEmbedding (𝓡 3) i := by
  obtain ⟨h, -, h0⟩ := isSmoothEmbedding_of_isKnotLagrangian hX hi
  refine ⟨⟨h.isEmbedding, h.contMDiff, fun m => h.isImmersion.injective_mfderiv (by simp) m⟩, ?_,
    fun m v w => ?_⟩
  · rw [finrank_eq_six hX.isSmoothEmbedding hX.range_eq]
    simp
  · have h1 := DFunLike.congr_fun (congrFun h0 m) ![v, w]
    refine Eq.trans (congrArg (σ.toFun (i m)) (funext fun j => ?_)) h1
    fin_cases j <;> rfl

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
