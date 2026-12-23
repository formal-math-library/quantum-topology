/-
Finite atlases of a Stein domain by charts with potentials.
-/
import Canon.Manifold3.SteinFillable

/-!
# Atlases with potentials

A compact Stein domain `{ρ ≤ c}` is covered by finitely many complex charts in which `ρ` is the sum
of a strictly convex function and the real part of a holomorphic function.  The structure collects
such an atlas with one constant for all bounds.

## Main definition

* `FurtherProofs.ContactClass.PotentialAtlas ρ c`: these atlases.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace FurtherProofs.ContactClass

/-- A finite atlas of the domain `{ρ ≤ c}` by complex charts with holomorphic functions `pot i` such
that `ρ - 2 Re (pot i)` is strictly convex in the chart, and a bound for all the data. -/
structure PotentialAtlas {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V]
    (ρ : V → ℝ) (c : ℝ) where
  /-- The number of charts. -/
  card : ℕ
  /-- The charts. -/
  chart : Fin card → OpenPartialHomeomorph V (ℂ × ℂ)
  /-- The potentials. -/
  pot : Fin card → ℂ × ℂ → ℂ
  /-- The bound. -/
  bound : ℝ
  /-- The bound is at least one. -/
  one_le_bound : 1 ≤ bound
  /-- The charts are complex charts. -/
  mem_maximalAtlas : ∀ i, chart i ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω V
  /-- The charts are onto the ball of radius four. -/
  subset_target : ∀ i, closedBall 0 4 ⊆ (chart i).target
  /-- The unit balls cover the domain. -/
  exists_mem : ∀ x, ρ x ≤ c → ∃ i, x ∈ (chart i).source ∧ ‖chart i x‖ ≤ 1
  /-- The potentials are holomorphic. -/
  differentiable_pot : ∀ i, Differentiable ℂ (pot i)
  /-- The difference is strictly convex. -/
  le_hessian : ∀ i, ∀ b ∈ closedBall (0 : ℂ × ℂ) 4, ∀ v : ℂ × ℂ, bound⁻¹ * ‖v‖ ^ 2 ≤
    fderiv ℝ (fderiv ℝ fun b => ρ ((chart i).symm b) - 2 * (pot i b).re) b v v
  /-- The second derivatives of the difference are bounded. -/
  norm_hessian_le : ∀ i, ∀ b ∈ closedBall (0 : ℂ × ℂ) 4,
    ‖fderiv ℝ (fderiv ℝ fun b => ρ ((chart i).symm b) - 2 * (pot i b).re) b‖ ≤ bound
  /-- The derivatives of `ρ` in the charts are bounded. -/
  norm_fderiv_le : ∀ i, ∀ b ∈ closedBall (0 : ℂ × ℂ) 4,
    ‖fderiv ℝ (ρ ∘ (chart i).symm) b‖ ≤ bound ∧
      ‖fderiv ℝ (fderiv ℝ (ρ ∘ (chart i).symm)) b‖ ≤ bound
  /-- The boundary is uniformly regular. -/
  le_norm_fderiv : ∀ i, ∀ b ∈ closedBall (0 : ℂ × ℂ) 4, ρ ((chart i).symm b) = c →
    bound⁻¹ ≤ ‖fderiv ℝ (ρ ∘ (chart i).symm) b‖
  /-- The transition maps are defined on balls of a fixed size and Lipschitz there, with their
  derivatives. -/
  transition : ∀ i j, ∀ x ∈ (chart i).source, x ∈ (chart j).source → ‖chart i x‖ ≤ 3 →
    ‖chart j x‖ ≤ 3 → ∀ b ∈ closedBall (chart i x) bound⁻¹, (chart i).symm b ∈ (chart j).source ∧
      ‖chart j ((chart i).symm b) - chart j x‖ ≤ bound * ‖b - chart i x‖ ∧
        ‖fderiv ℂ (chart j ∘ (chart i).symm) b - fderiv ℂ (chart j ∘ (chart i).symm) (chart i x)‖ ≤
          bound * ‖b - chart i x‖

end FurtherProofs.ContactClass
