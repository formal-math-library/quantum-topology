/-
Closed caps of the sphere of unit quaternions.
-/
import Canon.Lemmas.InstantonFloer.ClosedBalls

/-!
# Closed caps

The closed caps `r ≤ ⟨u, x⟩` of the sphere of unit quaternions, for `|r| < 1`, are closed balls.

## Main results

* `IsClosedBall.unit_mul`: closed balls are turned into closed balls by unit quaternions.
* `isClosedBall_cap`: closed caps are closed balls.
-/

open Set Metric SingularInstanton
open scoped Quaternion ContDiff

namespace Supplements.InstantonFamilies

/-- Multiplication by a unit quaternion carries closed balls of the sphere to closed balls. -/
theorem IsClosedBall.unit_mul {B : Set ℍ[ℝ]} (h : IsClosedBall B) {u : ℍ[ℝ]} (hu : ‖u‖ = 1) :
    IsClosedBall ((u * ·) '' B) := by
  obtain ⟨φ, ⟨hφ, h1⟩, hd, hi, rfl⟩ := h
  have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu
  have hL (p : EuclideanSpace ℝ (Fin 3)) : HasFDerivAt (fun p => u * φ p)
      (u • fderiv ℝ φ p) p := (hφ.differentiable (by simp) p).hasFDerivAt.const_mul u
  refine ⟨fun p => u * φ p, ⟨contDiff_const.mul hφ, fun p => by rw [norm_mul, hu, h1, one_mul]⟩,
    fun p hp => ?_, fun p hp q hq h => hi hp hq (mul_left_cancel₀ hu0 h), image_image _ _ _⟩
  rw [(hL p).fderiv]
  exact fun v w h => hd p hp (mul_left_cancel₀ hu0 h)

/-- The points of `ℝ³` that the inverse stereographic projection carries to a cap. -/
private theorem stereoInv_three_le_iff (q : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : -1 < r) :
    (Knot.stereoInv q : EuclideanSpace ℝ (Fin 4)) 3 ≤ -r ↔ ‖q‖ ^ 2 ≤ (1 - r) / (1 + r) := by
  rw [Knot.stereoInv_apply, le_div_iff₀ (by linarith)]
  change (‖q‖ ^ 2 - 1) / (‖q‖ ^ 2 + 1) ≤ -r ↔ _
  rw [div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- **Closed caps** of the sphere of unit quaternions are closed balls. -/
theorem isClosedBall_cap {u : ℍ[ℝ]} (hu : ‖u‖ = 1) {r : ℝ} (h1 : -1 < r) (h2 : r < 1) :
    IsClosedBall {x | ‖x‖ = 1 ∧ r ≤ (star u * x).re} := by
  have hr : 0 < (1 - r) / (1 + r) := div_pos (by linarith) (by linarith)
  have hs0 : 0 < √((1 - r) / (1 + r)) := Real.sqrt_pos.2 hr
  have hs2 : √((1 - r) / (1 + r)) ^ 2 = (1 - r) / (1 + r) := Real.sq_sqrt hr.le
  generalize √((1 - r) / (1 + r)) = s at hs0 hs2
  -- the unit `k` turns the caps around the pole of the projection to those around `u`
  have hre (y : ℍ[ℝ]) : (imUnit 2 * y).re = -y.imK := by
    rw [Quaternion.re_mul]
    simp [imUnit]
  have hu1 : star u * u = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hu, one_mul,
      Quaternion.coe_one]
  have hu2 : u * star u = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu, one_mul,
      Quaternion.coe_one]
  have hφ (p : EuclideanSpace ℝ (Fin 3)) : HasFDerivAt (fun p => s • p) (s • .id ℝ _) p :=
    (hasFDerivAt_id p).const_smul s
  have h := (isClosedBall_stereoInv (φ := fun p => s • p) (by fun_prop) (fun p _ => by
    rw [(hφ p).fderiv]
    exact fun v w h => smul_right_injective _ hs0.ne' h)
    (smul_right_injective _ hs0.ne').injOn).unit_mul (u := u * imUnit 2)
      (by rw [norm_mul, hu, norm_imUnit, one_mul])
  convert h using 1
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    obtain ⟨y, hy⟩ := exists_toQuaternion_eq (x := -imUnit 2 * (star u * x))
      (by rw [norm_mul, norm_mul, norm_neg, norm_star, norm_imUnit, hu, hx, one_mul, one_mul])
    have hky : imUnit 2 * toQuaternion y = star u * x := by
      rw [hy, ← mul_assoc, mul_neg, imUnit_mul_self, neg_neg, one_mul]
    have h3 : (y : EuclideanSpace ℝ (Fin 4)) 3 ≤ -r := by
      rw [← hky, hre] at hx'
      exact le_neg_of_le_neg hx'
    have h4 : (Knot.stereoInv (Knot.stereoProj y) : EuclideanSpace ℝ (Fin 4)) = y :=
      Knot.stereoInv_stereoProj (norm_eq_of_mem_sphere y) (by linarith)
    refine ⟨_, ⟨s⁻¹ • Knot.stereoProj y, mem_closedBall_zero_iff.2 ?_, rfl⟩, ?_⟩
    · rw [← h4, stereoInv_three_le_iff _ h1, ← hs2] at h3
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, inv_mul_le_one₀ hs0]
      exact (sq_le_sq₀ (norm_nonneg _) hs0.le).1 h3
    · dsimp only
      rw [smul_inv_smul₀ hs0.ne', h4, mul_assoc, hky, ← mul_assoc, hu2, one_mul]
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have h3 := (stereoInv_three_le_iff (s • p) h1).2 (by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hs2]
      exact mul_le_of_le_one_right hr.le (pow_le_one₀ (norm_nonneg _)
        (mem_closedBall_zero_iff.1 hp)))
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [norm_mul, norm_mul, hu, norm_imUnit, norm_toQuaternion, norm_eq_of_mem_sphere, one_mul,
        one_mul]
    · dsimp only
      rw [mul_assoc u, ← mul_assoc (star u), hu1, one_mul, hre]
      exact le_neg_of_le_neg h3

end Supplements.InstantonFamilies
