/-
The multiplication by a positive number as an embedding of a ball of `ℝ³` that preserves the
orientation, for the tests about local moves on tangles.
-/
import Canon.Lemmas.Knot.BallTangleCurves

/-!
# Scaling a ball of `ℝ³`

The map `x ↦ k • x` with `0 < k` is a smooth embedding of every ball, its derivative within a
closed ball is `k` times the identity, of determinant `k ^ 3`, and it takes the closed and the
open unit ball about the origin onto the closed and the open ball of radius `k`.
-/

open Set Metric
open scoped ContDiff

namespace Knot.BallCurve

variable {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ}

/-- The derivative within a ball of the multiplication by a number. -/
theorem fderivWithin_smul_closedBall (k : ℝ) (hr : 0 < r) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ closedBall c r) :
    fderivWithin ℝ (fun y : EuclideanSpace ℝ (Fin 3) => k • y) (closedBall c r) x =
      k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :=
  ((hasFDerivAt_id x).const_smul k).hasFDerivWithinAt.fderivWithin
    (uniqueDiffWithinAt_closedBall hr hx)

/-- The multiplication by a positive number preserves the orientation: the determinant of its
derivative within a ball is positive. -/
theorem det_fderivWithin_smul_closedBall_pos {k : ℝ} (hk : 0 < k) (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ closedBall c r) :
    0 < (fderivWithin ℝ (fun y : EuclideanSpace ℝ (Fin 3) => k • y) (closedBall c r) x).det := by
  rw [fderivWithin_smul_closedBall k hr hx]
  have h : ((k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = k • LinearMap.id := rfl
  rw [ContinuousLinearMap.det, h, LinearMap.det_smul, LinearMap.det_id, mul_one]
  exact pow_pos hk _

/-- The multiplication by a number is smooth. -/
theorem contDiffOn_smul (k : ℝ) (s : Set (EuclideanSpace ℝ (Fin 3))) :
    ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) => k • y) s :=
  (contDiff_const_smul k).contDiffOn

/-- The multiplication by a number other than zero is injective. -/
theorem injOn_smul {k : ℝ} (hk : k ≠ 0) (s : Set (EuclideanSpace ℝ (Fin 3))) :
    InjOn (fun y : EuclideanSpace ℝ (Fin 3) => k • y) s :=
  fun _ _ _ _ h => smul_right_injective _ hk h

/-- The image of the closed unit ball under the multiplication by a positive number `k` is the
closed ball of radius `k`. -/
theorem mem_image_smul_closedBall {k : ℝ} (hk : 0 < k) {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ (fun y : EuclideanSpace ℝ (Fin 3) => k • y) '' closedBall 0 1 ↔ dist x 0 ≤ k := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hk.le]
    have := mem_closedBall_zero_iff.1 hy
    nlinarith
  · intro h
    rw [dist_zero_right] at h
    refine ⟨k⁻¹ • x, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hk.le,
        inv_mul_le_iff₀ hk]
      linarith
    · show k • k⁻¹ • x = x
      rw [smul_smul, mul_inv_cancel₀ hk.ne', one_smul]

/-- The image of the open unit ball under the multiplication by a positive number `k` is the open
ball of radius `k`. -/
theorem mem_image_smul_ball {k : ℝ} (hk : 0 < k) {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ (fun y : EuclideanSpace ℝ (Fin 3) => k • y) '' ball 0 1 ↔ dist x 0 < k := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hk.le]
    have := mem_ball_zero_iff.1 hy
    nlinarith
  · intro h
    rw [dist_zero_right] at h
    refine ⟨k⁻¹ • x, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hk.le,
        inv_mul_lt_iff₀ hk]
      linarith
    · show k • k⁻¹ • x = x
      rw [smul_smul, mul_inv_cancel₀ hk.ne', one_smul]

/-- The multiplication by a positive number less than `1` takes the closed unit ball into the
open unit ball. -/
theorem mapsTo_smul_closedBall {k : ℝ} (hk : 0 < k) (hk1 : k < 1) :
    MapsTo (fun y : EuclideanSpace ℝ (Fin 3) => k • y) (closedBall 0 1) (ball 0 1) := fun x hx => by
  have h := (mem_image_smul_closedBall hk).1 (mem_image_of_mem _ hx)
  exact mem_ball.2 (lt_of_le_of_lt h hk1)

end Knot.BallCurve
