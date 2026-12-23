import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Orientation
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Sides

/-!
# The orientation is read at one point

A diffeomorphism of space preserves the orientation as soon as it does so at one point; equivalent
markings preserve it together.

## Main results

* `HandleCalculus.Gamma4.isPositive_of_pos_at`, `HandleCalculus.Gamma4.MarkingEquiv.isPositive`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

variable {φ ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- **The orientation is read at one point.** -/
theorem isPositive_of_pos_at {x : ℂ × ℝ}
    (h : 0 < LinearMap.det ((fderiv ℝ φ x : (ℂ × ℝ) →L[ℝ] ℂ × ℝ) : (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ)) :
    IsPositive φ := fun y => by
  have hc : Continuous fun z =>
      LinearMap.det ((fderiv ℝ φ z : (ℂ × ℝ) →L[ℝ] ℂ × ℝ) : (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ) :=
    ContinuousLinearMap.continuous_det.comp (φ.contDiff.continuous_fderiv (by simp))
  by_contra hy
  obtain ⟨z, -, hz⟩ := isPreconnected_univ.intermediate_value (mem_univ y) (mem_univ x)
    hc.continuousOn ⟨not_lt.1 hy, h.le⟩
  exact det_fderiv_ne_zero φ z hz

/-- Diffeomorphisms equal near a point preserve the orientation together. -/
theorem IsPositive.of_eventuallyEq (hψ : IsPositive ψ) {x : ℂ × ℝ}
    (h : (φ : ℂ × ℝ → ℂ × ℝ) =ᶠ[𝓝 x] ψ) : IsPositive φ :=
  isPositive_of_pos_at (x := x) (by rw [h.fderiv_eq]; exact hψ x)

/-- Equivalent markings preserve the orientation together. -/
theorem MarkingEquiv.isPositive (h : MarkingEquiv φ ψ) (hφ : IsPositive φ) : IsPositive ψ := by
  obtain ⟨Φ, hΦ, -, h0, h1⟩ := h
  have hn : unitBall ∈ 𝓝 (0 : ℂ × ℝ) := mem_interior_iff_mem_nhds.1 (by
    rw [interior_unitBall]
    simp [Canon.Alexander.roundBall, Canon.Alexander.sqNorm])
  exact (IsPositive.of_path hΦ (hφ.of_eventuallyEq (Filter.eventuallyEq_of_mem hn h0))
    1).of_eventuallyEq (Filter.eventuallyEq_of_mem hn h1).symm

end HandleCalculus.Gamma4

end
