/-
Operators with closed range on the vectors which a projection fixes.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.Solve

/-!
# The gap on the image of a projection

A regular operator is bounded below off its kernel, which is finite dimensional.  If the kernel
contains no vector which a given projection fixes, then the operator is bounded below on the vectors
which it fixes, though the projection need not commute with the operator.

## Main results

* `SpectralFlow.RegularOperator.exists_norm_le_of_projection`
-/

open Module

namespace SpectralFlow.RegularOperator

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {T p : End ℝ X}

/-- **The gap on the vectors which a projection fixes.** -/
theorem exists_norm_le_of_projection (hT : RegularOperator T) (hp : ∀ u, ‖p u‖ ≤ ‖u‖)
    (h0 : ∀ u, T u = 0 → p u = u → u = 0) : ∃ C > 0, ∀ u, p u = u → ‖u‖ ≤ C * ‖T u‖ := by
  obtain ⟨c, hc, hcb⟩ := hT.exists_pos_le_norm_sub_orthogonal 0
  have hker : LinearMap.ker (T - (0 : ℝ) • LinearMap.id) = LinearMap.ker T := by
    rw [zero_smul, sub_zero]
  rw [hker] at hcb
  have : FiniteDimensional ℝ (LinearMap.ker T) := hker ▸ hT.finiteDimensional_ker_sub 0
  set N := LinearMap.ker T
  set f : N →ₗ[ℝ] X := (LinearMap.id - p) ∘ₗ N.subtype
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot'.2 fun k hk =>
    Subtype.ext (h0 k (LinearMap.mem_ker.1 k.2) (sub_eq_zero.1 hk).symm)
  obtain ⟨K, hK, hKf⟩ := f.exists_antilipschitzWith hf
  refine ⟨(1 + 2 * K) / c, by positivity, fun u hpu => ?_⟩
  set k : N := N.orthogonalProjectionOnto u
  set u' := u - k
  have hu' : c * ‖u'‖ ≤ ‖T u‖ := by
    have h1 := hcb u' (N.sub_starProjection_mem_orthogonal u)
    rwa [zero_smul, sub_zero, map_sub, LinearMap.mem_ker.1 k.2, sub_zero] at h1
  have hk : ‖(k : X)‖ ≤ K * (2 * ‖u'‖) := by
    have h1 := hKf.le_mul_dist k 0
    rw [map_zero, dist_zero_right, dist_zero_right] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    have h2 : f k = -(u' - p u') := by
      show (k : X) - p k = _
      rw [show (k : X) = u - u' from (sub_sub_cancel u _).symm, map_sub, hpu]
      abel
    rw [h2, norm_neg]
    exact (norm_sub_le _ _).trans (by linarith [hp u'])
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  have h1 : ‖u‖ ≤ ‖u'‖ + ‖(k : X)‖ := by
    have h2 := norm_add_le u' (k : X)
    rwa [sub_add_cancel] at h2
  have h3 : (0 : ℝ) ≤ 1 + 2 * K := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hu' h3]

end SpectralFlow.RegularOperator
