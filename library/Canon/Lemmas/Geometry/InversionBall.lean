/-
Inversion of the unit ball of a real inner product space about a point of the unit sphere.
-/
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Inversion of the unit ball about a boundary point

Let `c` be a unit vector of a real inner product space.  The inversion with centre `c` and radius
`√2` exchanges the closed unit ball minus `c` with the closed half-space `{y | ⟪y, c⟫ ≤ 0}`, the
unit sphere minus `c` with the hyperplane `{y | ⟪y, c⟫ = 0}`, and the open unit ball with the open
half-space `{y | ⟪y, c⟫ < 0}`.  All of this follows from the identity
`⟪inversion c √2 x, c⟫ * dist x c ^ 2 = ‖x‖ ^ 2 - 1` (`EuclideanGeometry.inner_inversion_mul`).
-/

open scoped RealInnerProductSpace

namespace EuclideanGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {c x : V}

/-- The basic identity for the inversion of radius `√2` about a unit vector `c`. -/
theorem inner_inversion_mul (hc : ‖c‖ = 1) (hx : x ≠ c) :
    ⟪inversion c (Real.sqrt 2) x, c⟫ * dist x c ^ 2 = ‖x‖ ^ 2 - 1 := by
  have hd : dist x c ≠ 0 := dist_ne_zero.2 hx
  have h1 : dist x c ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, c⟫ + 1 := by
    rw [dist_eq_norm, norm_sub_sq_real, hc]; ring
  have hcc : ⟪c, c⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
  simp only [inversion, vsub_eq_sub, vadd_eq_add, inner_add_left, inner_smul_left, inner_sub_left,
    hcc, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), conj_trivial]
  field_simp
  rw [h1]; ring

/-- A point other than `c` lies in the closed unit ball iff its inversion lies in the closed
half-space `⟪y, c⟫ ≤ 0`. -/
theorem inner_inversion_nonpos_iff (hc : ‖c‖ = 1) (hx : x ≠ c) :
    ⟪inversion c (Real.sqrt 2) x, c⟫ ≤ 0 ↔ ‖x‖ ≤ 1 := by
  have hd : 0 < dist x c ^ 2 := by positivity [dist_pos.2 hx]
  have h := inner_inversion_mul hc hx
  constructor
  · intro hle
    have : ‖x‖ ^ 2 - 1 ≤ 0 := by rw [← h]; exact mul_nonpos_of_nonpos_of_nonneg hle hd.le
    nlinarith [norm_nonneg x]
  · intro hle
    have : ‖x‖ ^ 2 - 1 ≤ 0 := by nlinarith [norm_nonneg x]
    rw [← h] at this
    by_contra hpos
    nlinarith [mul_pos (not_le.1 hpos) hd]

/-- A point other than `c` lies on the unit sphere iff its inversion lies in the hyperplane
`⟪y, c⟫ = 0`. -/
theorem inner_inversion_eq_zero_iff (hc : ‖c‖ = 1) (hx : x ≠ c) :
    ⟪inversion c (Real.sqrt 2) x, c⟫ = 0 ↔ ‖x‖ = 1 := by
  have hd : 0 < dist x c ^ 2 := by positivity [dist_pos.2 hx]
  have h := inner_inversion_mul hc hx
  constructor
  · intro h0
    rw [h0, zero_mul] at h
    have : ‖x‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg x]
  · intro h1
    rw [h1] at h
    have : ⟪inversion c (Real.sqrt 2) x, c⟫ * dist x c ^ 2 = 0 := by rw [h]; norm_num
    rcases mul_eq_zero.1 this with h0 | h0
    · exact h0
    · exact absurd h0 hd.ne'

/-- A point other than `c` lies in the open unit ball iff its inversion lies in the open
half-space `⟪y, c⟫ < 0`. -/
theorem inner_inversion_neg_iff (hc : ‖c‖ = 1) (hx : x ≠ c) :
    ⟪inversion c (Real.sqrt 2) x, c⟫ < 0 ↔ ‖x‖ < 1 := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, inner_inversion_nonpos_iff hc hx, Ne, Ne,
    inner_inversion_eq_zero_iff hc hx]

/-- A point of the closed half-space `⟪y, c⟫ ≤ 0` is different from the unit vector `c`. -/
theorem ne_of_inner_nonpos (hc : ‖c‖ = 1) (hx : ⟪x, c⟫ ≤ 0) : x ≠ c := by
  rintro rfl
  rw [real_inner_self_eq_norm_sq, hc] at hx
  norm_num at hx

end EuclideanGeometry
