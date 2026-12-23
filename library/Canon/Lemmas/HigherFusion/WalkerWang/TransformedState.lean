import Canon.HigherFusion.WalkerWang.Excitation
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The state that an operator makes from a state

## Main results

* `HigherFusion.WalkerWang.transform_apply_eq_inner`: an operator `a` makes from the state of a
  vector `Ω` the state of the vector `a Ω`, normalised.
-/

open scoped InnerProductSpace

namespace HigherFusion.WalkerWang

/-- **The state made by an operator is the state of the image vector.**  If `ψ` is the state of the
vector `Ω` in a representation `π`, then the state that `a` makes from `ψ` is that of the unit
vector in the direction of `π a Ω`. -/
theorem transform_apply_eq_inner {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {ψ : A →ₗ[ℂ] ℂ} {Ω : H}
    (hψ : ∀ x, ψ x = ⟪Ω, π x Ω⟫_ℂ) {a : A} {v : H} (hv : (‖π a Ω‖ : ℂ) • v = π a Ω)
    (ha : π a Ω ≠ 0) (x : A) : transform ψ a x = ⟪v, π x v⟫_ℂ := by
  have h (y : A) : ψ (star a * y * a) = ⟪π a Ω, π y (π a Ω)⟫_ℂ := by
    rw [hψ, map_mul, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_inner_right _ _ _
  have h₁ : ψ (star a * a) = (‖π a Ω‖ : ℂ) ^ 2 := by
    have h₁ := h 1
    rw [mul_one, map_one] at h₁
    exact h₁.trans (inner_self_eq_norm_sq_to_K _)
  have h₂ : ⟪π a Ω, π x (π a Ω)⟫_ℂ = (‖π a Ω‖ : ℂ) ^ 2 * ⟪v, π x v⟫_ℂ := by
    conv_lhs => rw [← hv]
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    ring
  have hn : (‖π a Ω‖ : ℂ) ^ 2 ≠ 0 := by simpa using ha
  change (ψ (star a * a))⁻¹ * ψ (star a * (x * a)) = _
  rw [← mul_assoc, h, h₁, h₂, inv_mul_cancel_left₀ hn]

end HigherFusion.WalkerWang
