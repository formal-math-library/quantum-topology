/-
Equations for symmetric operators on the vectors which a projection fixes.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.Solve

/-!
# Solving on the image of a projection

A solvable operator which preserves the vectors which an orthogonal projection fixes, and has no
kernel among them, is onto there.

## Main results

* `SpectralFlow.SolvableOperator.exists_apply_eq_of_projection`
-/

open Module
open scoped RealInnerProductSpace

namespace SpectralFlow

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {T p : End ℝ X}

/-- A linear map which does not increase norms has its fixed vectors orthogonal to its kernel. -/
theorem inner_eq_zero_of_norm_map_le (hp : ∀ u, ‖p u‖ ≤ ‖u‖) {u w : X} (hu : p u = u)
    (hw : p w = 0) : ⟪u, w⟫ = 0 := by
  have h : ∀ t : ℝ, 0 ≤ 2 * t * ⟪u, w⟫ + t ^ 2 * ‖w‖ ^ 2 := fun t => by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hp (u + t • w)) 2
    rw [map_add, map_smul, hu, hw, smul_zero, add_zero, norm_add_sq_real, real_inner_smul_right,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
    linarith
  have h1 := h (-⟪u, w⟫ / (‖w‖ ^ 2 + 1))
  have h2 : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have h3 : 2 * (-⟪u, w⟫ / (‖w‖ ^ 2 + 1)) * ⟪u, w⟫ + (-⟪u, w⟫ / (‖w‖ ^ 2 + 1)) ^ 2 * ‖w‖ ^ 2 =
      -(⟪u, w⟫ ^ 2 * (‖w‖ ^ 2 + 2) / (‖w‖ ^ 2 + 1) ^ 2) := by
    field_simp
    ring
  rw [h3, neg_nonneg, div_le_iff₀ (by positivity), zero_mul] at h1
  nlinarith [sq_nonneg ⟪u, w⟫, sq_nonneg ‖w‖]

/-- **The equation on the vectors which a projection fixes.** -/
theorem SolvableOperator.exists_apply_eq_of_projection (hT : SolvableOperator T)
    (hp : ∀ u, ‖p u‖ ≤ ‖u‖) (hpp : ∀ u, p (p u) = p u) (hTp : ∀ u, p u = u → p (T u) = T u)
    (h0 : ∀ u, T u = 0 → p u = u → u = 0) {f : X} (hf : p f = f) : ∃ u, p u = u ∧ T u = f := by
  have hinner : ∀ u w, p w = w → ⟪p u, w⟫ = ⟪u, w⟫ := fun u w hw => by
    have h := inner_eq_zero_of_norm_map_le hp hw (w := u - p u) (by rw [map_sub, hpp, sub_self])
    rw [inner_sub_right, real_inner_comm, real_inner_comm (p u)] at h
    linarith
  have hT' : ∀ u w, p w = w → ⟪T (p u), w⟫ = ⟪T u, w⟫ := fun u w hw => by
    rw [hT.isSymmetric, hinner _ _ (hTp w hw), hT.isSymmetric]
  obtain ⟨u, hu, -⟩ := hT.exists_apply_sub_eq 0 (f := f) fun z hz => by
    rw [zero_smul] at hz
    have h1 : p z = 0 := h0 _ ((inner_self_eq_zero (𝕜 := ℝ)).1 <| by
      rw [hT' z _ (hTp _ (hpp z)), hz, inner_zero_left]) (hpp z)
    exact inner_eq_zero_of_norm_map_le hp hf h1
  rw [zero_smul, sub_zero] at hu
  have h2 : p (T (p u) - f) = T (p u) - f := by rw [map_sub, hTp _ (hpp u), hf]
  refine ⟨p u, hpp u, sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_)⟩
  rw [inner_sub_left, hT' u _ h2, hu, sub_self]

end SpectralFlow
