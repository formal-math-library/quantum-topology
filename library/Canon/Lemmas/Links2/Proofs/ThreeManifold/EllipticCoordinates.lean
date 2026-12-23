/-
Elliptic coordinates on a half-space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Elliptic coordinates on a half-space

A homeomorphism of `([-1, 1] × ℝ) × [0, ∞)` with the half-space, which flattens the two corners.
The half-disc of radius one, times the last coordinate, is the part of height at most one.

The points of height `v` form the half-ellipse `a² / v² + 2b² / (1 + v²) = 1`.  For `v = 1` it is
the half-circle; so the ellipses are not confocal, as those of the usual elliptic coordinates are.
-/

open Set
open scoped NNReal

noncomputable section

namespace Published2.Links.ThreeManifold

/-- The square `s` of the height of the point `(a, b)` of the half-plane: if it is positive, then
`a² / s + 2b² / (1 + s) = 1`. -/
private def sqHeight (a b : ℝ) : ℝ :=
  (a ^ 2 + 2 * b ^ 2 - 1 + √((a ^ 2 + 2 * b ^ 2 - 1) ^ 2 + 4 * a ^ 2)) / 2

private theorem sqHeight_spec (a b : ℝ) : 0 ≤ sqHeight a b ∧ 2 * b ^ 2 ≤ 1 + sqHeight a b ∧
    sqHeight a b ^ 2 = (a ^ 2 + 2 * b ^ 2 - 1) * sqHeight a b + a ^ 2 := by
  have h := Real.sq_sqrt (show 0 ≤ (a ^ 2 + 2 * b ^ 2 - 1) ^ 2 + 4 * a ^ 2 by positivity)
  have h1 := abs_le.1 (Real.abs_le_sqrt (show (a ^ 2 + 2 * b ^ 2 - 1) ^ 2 ≤
    (a ^ 2 + 2 * b ^ 2 - 1) ^ 2 + 4 * a ^ 2 by nlinarith))
  refine ⟨?_, ?_, ?_⟩ <;> rw [sqHeight]
  · linarith [h1.1]
  · nlinarith [h1.2]
  · linear_combination h / 4

private theorem sqHeight_eq {u v : ℝ} (hu : u ^ 2 ≤ 1) :
    sqHeight (v * √(1 - u ^ 2)) (u * √((1 + v ^ 2) / 2)) = v ^ 2 := by
  have h : (v ^ 2 * (1 - u ^ 2) + 2 * (u ^ 2 * ((1 + v ^ 2) / 2)) - 1) ^ 2 +
      4 * (v ^ 2 * (1 - u ^ 2)) = (v ^ 2 + (1 - u ^ 2)) ^ 2 := by ring
  rw [sqHeight, mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.2 hu), Real.sq_sqrt (by positivity), h,
    Real.sqrt_sq (by nlinarith)]
  ring

/-- Coordinates on the half-space in which the points of one height form half-ellipses, not confocal
ones.  The half-cylinder of radius one is at height one. -/
def elliptic : (Icc (-1 : ℝ) 1 × ℝ) × ℝ≥0 ≃ₜ EuclideanHalfSpace 3 where
  toFun p := ⟨!₂[p.2 * √(1 - p.1.1 ^ 2), p.1.1 * √((1 + p.2 ^ 2) / 2), p.1.2],
    mul_nonneg p.2.2 (Real.sqrt_nonneg _)⟩
  invFun y := ((⟨y.1 1 / √((1 + sqHeight (y.1 0) (y.1 1)) / 2), abs_le.1 <| by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_one_of_le₀ (Real.abs_le_sqrt (by linarith [(sqHeight_spec (y.1 0) (y.1 1)).2.1]))
      (Real.sqrt_nonneg _)⟩, y.1 2), ⟨√(sqHeight (y.1 0) (y.1 1)), Real.sqrt_nonneg _⟩)
  left_inv := by
    rintro ⟨⟨⟨u, hu⟩, s⟩, v⟩
    have hu' : u ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one u).2 (abs_le.2 hu)
    have h0 : √((1 + (v : ℝ) ^ 2) / 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) (NNReal.eq ?_)
    · show u * √((1 + (v : ℝ) ^ 2) / 2) /
        √((1 + sqHeight (v * √(1 - u ^ 2)) (u * √((1 + v ^ 2) / 2))) / 2) = u
      rw [sqHeight_eq hu', mul_div_cancel_right₀ _ h0]
    · show √(sqHeight (v * √(1 - u ^ 2)) (u * √((1 + v ^ 2) / 2))) = v
      rw [sqHeight_eq hu', Real.sqrt_sq v.coe_nonneg]
  right_inv := by
    rintro ⟨y, hy⟩
    obtain ⟨h0, h1, h2⟩ := sqHeight_spec (y 0) (y 1)
    set w := sqHeight (y 0) (y 1)
    have h3 : 0 < (1 + w) / 2 := by positivity
    have h4 : w * (1 - (y 1 / √((1 + w) / 2)) ^ 2) = y 0 ^ 2 := by
      rw [div_pow, Real.sq_sqrt h3.le]
      field_simp
      linear_combination h2
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    · show √w * √(1 - (y 1 / √((1 + w) / 2)) ^ 2) = y 0
      rw [← Real.sqrt_mul h0, h4, Real.sqrt_sq hy]
    · show y 1 / √((1 + w) / 2) * √((1 + √w ^ 2) / 2) = y 1
      rw [Real.sq_sqrt h0, div_mul_cancel₀ _ (Real.sqrt_pos.2 h3).ne']
    · rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    have h0 : Continuous fun y : EuclideanHalfSpace 3 => sqHeight (y.1 0) (y.1 1) := by
      unfold sqHeight
      fun_prop
    refine ((Continuous.subtype_mk ?_ _).prodMk (by fun_prop)).prodMk (by fun_prop)
    refine Continuous.div (by fun_prop) (by fun_prop) fun y => ?_
    exact (Real.sqrt_pos.2 (by linarith [(sqHeight_spec (y.1 0) (y.1 1)).1])).ne'

theorem elliptic_apply_two (p : (Icc (-1 : ℝ) 1 × ℝ) × ℝ≥0) : (elliptic p).1 2 = p.1.2 := rfl

/-- The points over the edge of the half-space. -/
theorem elliptic_apply_zero_eq_zero_iff (p : (Icc (-1 : ℝ) 1 × ℝ) × ℝ≥0) :
    (elliptic p).1 0 = 0 ↔ p.2 = 0 ∨ |(p.1.1 : ℝ)| = 1 := by
  have hu : (p.1.1 : ℝ) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_le.2 p.1.1.2)
  show (p.2 : ℝ) * √(1 - (p.1.1 : ℝ) ^ 2) = 0 ↔ _
  rw [mul_eq_zero, NNReal.coe_eq_zero, Real.sqrt_eq_zero (by linarith), sub_eq_zero,
    eq_comm (a := 1), ← sq_abs, pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero]

private theorem elliptic_sq (p : (Icc (-1 : ℝ) 1 × ℝ) × ℝ≥0) :
    (elliptic p).1 0 ^ 2 + (elliptic p).1 1 ^ 2 =
      1 - (1 - (p.2 : ℝ) ^ 2) * (1 - (p.1.1 : ℝ) ^ 2 / 2) := by
  have hu : (p.1.1 : ℝ) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_le.2 p.1.1.2)
  show ((p.2 : ℝ) * √(1 - (p.1.1 : ℝ) ^ 2)) ^ 2 +
    ((p.1.1 : ℝ) * √((1 + (p.2 : ℝ) ^ 2) / 2)) ^ 2 = _
  rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.2 hu), Real.sq_sqrt (by positivity)]
  ring

theorem elliptic_sq_le_iff (p : (Icc (-1 : ℝ) 1 × ℝ) × ℝ≥0) :
    (elliptic p).1 0 ^ 2 + (elliptic p).1 1 ^ 2 ≤ 1 ↔ p.2 ≤ 1 := by
  have hu : (p.1.1 : ℝ) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_le.2 p.1.1.2)
  rw [elliptic_sq, sub_le_self_iff, mul_nonneg_iff_of_pos_right (by linarith), sub_nonneg,
    sq_le_one_iff₀ p.2.coe_nonneg, NNReal.coe_le_one]

theorem elliptic_sq_eq (p : (Icc (-1 : ℝ) 1 × ℝ) × ℝ≥0) :
    (elliptic p).1 0 ^ 2 + (elliptic p).1 1 ^ 2 = 1 ↔ p.2 = 1 := by
  have hu : (p.1.1 : ℝ) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_le.2 p.1.1.2)
  have h : (1 : ℝ) - (p.1.1 : ℝ) ^ 2 / 2 ≠ 0 := by linarith
  rw [elliptic_sq, sub_eq_self, mul_eq_zero, or_iff_left h, sub_eq_zero, eq_comm,
    pow_eq_one_iff_of_nonneg p.2.coe_nonneg two_ne_zero, NNReal.coe_eq_one]

end Published2.Links.ThreeManifold
