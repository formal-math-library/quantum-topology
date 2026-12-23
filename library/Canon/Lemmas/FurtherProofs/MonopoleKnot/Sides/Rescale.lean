/-
Collars with a multiple of their depth.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.Collar

/-!
# Rescaled collars

The depth in a collar of the boundary may be multiplied by a positive function on the boundary.

## Main results

* `MonopoleKnot.Sides.exists_rescaledCollar`
-/

open Set Function
open scoped Manifold ContDiff
open Manifold (halfLineCoord halfLineMk)
open GaugeAnalysis.Closure

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- **Rescaled collars.**  A collar remains one when its depth is multiplied by a positive smooth
function on the boundary. -/
theorem exists_rescaledCollar (K : BoundaryCollar M) {τ : (𝓡∂ 3).boundary M → ℝ}
    (hτ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ τ) (h0 : ∀ m, 0 < τ m) :
    ∃ K' : BoundaryCollar M, ∀ t, 0 ≤ t → ∀ m, K'.lift (t, m) = K.lift (t * τ m, m) := by
  let Θ : ((𝓡∂ 3).boundary M → ℝ) → EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M →
      EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M := fun σ q =>
    (halfLineMk (halfLineCoord q.1 * σ q.2), q.2)
  have hΘ : ∀ {σ : (𝓡∂ 3).boundary M → ℝ}, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ σ → (∀ m, 0 < σ m) →
      ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ (Θ σ) := fun hσ h1 =>
    (Manifold.contMDiff_halfLineMk_comp
      ((Manifold.contMDiff_halfLineCoord.comp contMDiff_fst).mul (hσ.comp contMDiff_snd))
        fun q => mul_nonneg (Manifold.halfLineCoord_nonneg _) (h1 _).le).prodMk contMDiff_snd
  have hinv : ∀ {σ σ' : (𝓡∂ 3).boundary M → ℝ}, (∀ m, 0 < σ m) → (∀ m, σ m * σ' m = 1) →
      LeftInverse (Θ σ') (Θ σ) := fun {σ σ'} h1 h2 q => by
    refine Prod.ext ?_ rfl
    change halfLineMk (halfLineCoord (halfLineMk (halfLineCoord q.1 * σ q.2)) * σ' q.2) = q.1
    rw [Manifold.halfLineCoord_mk_of_nonneg (mul_nonneg (Manifold.halfLineCoord_nonneg _)
      (h1 _).le), mul_assoc, h2, mul_one, Manifold.halfLineMk_coord]
  let D : Diffeomorph ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2))
      (EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) (EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) ∞ :=
    { toFun := Θ τ
      invFun := Θ fun m => (τ m)⁻¹
      left_inv := hinv h0 fun m => mul_inv_cancel₀ (h0 m).ne'
      right_inv := hinv (fun m => inv_pos.2 (h0 m)) fun m => inv_mul_cancel₀ (h0 m).ne'
      contMDiff_toFun := hΘ hτ h0
      contMDiff_invFun := hΘ (hτ.inv₀ fun m => (h0 m).ne') fun m => inv_pos.2 (h0 m) }
  refine ⟨{
    toFun := K.toFun ∘ D
    isLocalDiffeomorph := fun q => (D.isLocalDiffeomorph q).comp _ _ (K.isLocalDiffeomorph _)
    isOpenEmbedding := K.isOpenEmbedding.comp D.toHomeomorph.isOpenEmbedding
    apply_zero := fun m => ?_
    isInteriorPoint := fun t m ht => K.isInteriorPoint _ _ ?_ }, fun t ht m => ?_⟩
  · change K.toFun (halfLineMk (halfLineCoord (halfLineMk 0) * τ m), m) = m
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, zero_mul, K.apply_zero]
  · change 0 < halfLineCoord (halfLineMk (halfLineCoord t * τ m))
    rw [Manifold.halfLineCoord_mk_of_nonneg (mul_pos ht (h0 m)).le]
    exact mul_pos ht (h0 m)
  · change K.toFun (halfLineMk (halfLineCoord (halfLineMk t) * τ m), m) = _
    rw [Manifold.halfLineCoord_mk_of_nonneg ht]
    rfl

end FurtherProofs.MonopoleKnot.Sides
