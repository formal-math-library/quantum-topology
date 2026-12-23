/-
A framing of the 3-sphere for the standard Heegaard diagram of genus one: the rotation and the
twist along the lower circle.
-/
import Canon.Lemmas.Kuperberg.CliffordFrameDefs
import Canon.Lemmas.Kuperberg.FramedParaboloid

/-!
# Rotation and twist of the turned frame along the two circles of the Clifford torus

Along the lower circle `(cos τ, sin τ, -1, 0) / √2` and along the upper circle
`(-1, 0, cos τ, sin τ) / √2` the angle from the combing to the tangent and the angle of the
normal in the plane of the last two frame vectors have continuous choices with explicit values at
`0`, `π` and `2π`.
-/

open scoped Real Topology
open Set Filter

namespace Kuperberg

/-! ### Angles of products -/

/-- A plane vector has the angle `a` exactly when it is a positive multiple of the unit vector
of direction `2πa`. -/
private theorem isAngle_iff_exists_pos {x y a : ℝ} :
    IsAngle x y a ↔
      ∃ r : ℝ, 0 < r ∧ x = r * Real.cos (2 * π * a) ∧ y = r * Real.sin (2 * π * a) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨_, h2, ?_, ?_⟩
    · linear_combination Real.sin (2 * π * a) * h1 - x * Real.sin_sq_add_cos_sq (2 * π * a)
    · linear_combination -Real.cos (2 * π * a) * h1 - y * Real.sin_sq_add_cos_sq (2 * π * a)
  · rintro ⟨r, hr, rfl, rfl⟩
    refine ⟨by ring, ?_⟩
    have e : r * Real.cos (2 * π * a) * Real.cos (2 * π * a) +
        r * Real.sin (2 * π * a) * Real.sin (2 * π * a) = r := by
      linear_combination r * Real.sin_sq_add_cos_sq (2 * π * a)
    rw [e]
    exact hr

/-- The product of two plane vectors, as complex numbers, has the sum of their angles as an
angle. -/
private theorem IsAngle.mul {x₁ y₁ a₁ x₂ y₂ a₂ : ℝ} (h₁ : IsAngle x₁ y₁ a₁)
    (h₂ : IsAngle x₂ y₂ a₂) :
    IsAngle (x₁ * x₂ - y₁ * y₂) (x₁ * y₂ + y₁ * x₂) (a₁ + a₂) := by
  obtain ⟨r₁, hr₁, rfl, rfl⟩ := isAngle_iff_exists_pos.1 h₁
  obtain ⟨r₂, hr₂, rfl, rfl⟩ := isAngle_iff_exists_pos.1 h₂
  refine isAngle_iff_exists_pos.2 ⟨r₁ * r₂, mul_pos hr₁ hr₂, ?_, ?_⟩
  · rw [mul_add, Real.cos_add]
    ring
  · rw [mul_add, Real.sin_add]
    ring

/-- A positive multiple of a plane vector has the angles of the vector. -/
private theorem IsAngle.smul {x y a r : ℝ} (h : IsAngle x y a) (hr : 0 < r) :
    IsAngle (r * x) (r * y) a := by
  obtain ⟨s, hs, rfl, rfl⟩ := isAngle_iff_exists_pos.1 h
  exact isAngle_iff_exists_pos.2 ⟨r * s, mul_pos hr hs, by ring, by ring⟩

/-- A plane vector with positive first coordinate has the arc tangent of its slope, in units of
a full turn, as an angle. -/
private theorem isAngle_arctan {x y : ℝ} (hx : 0 < x) :
    IsAngle x y (Real.arctan (y / x) / (2 * π)) := by
  have e : 2 * π * (Real.arctan (y / x) / (2 * π)) = Real.arctan (y / x) := by
    field_simp
  have hr : 0 < √(1 + (y / x) ^ 2) := by positivity
  refine isAngle_iff_exists_pos.2 ⟨x * √(1 + (y / x) ^ 2), by positivity, ?_, ?_⟩
  · rw [e, Real.cos_arctan]
    field_simp
  · rw [e, Real.sin_arctan]
    field_simp

/-- The unit vector of direction `β` has the angle `β / 2π`. -/
private theorem isAngle_cos_sin (β : ℝ) : IsAngle (Real.cos β) (Real.sin β) (β / (2 * π)) := by
  have e : 2 * π * (β / (2 * π)) = β := by
    field_simp
  refine isAngle_iff_exists_pos.2 ⟨1, one_pos, ?_, ?_⟩ <;> rw [e, one_mul]

/-- The diagonal vector `(1, 1)` has an eighth of a turn as an angle. -/
private theorem isAngle_one_one : IsAngle 1 1 (1 / 8) := by
  have e : 2 * π * (1 / 8) = π / 4 := by ring
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine isAngle_iff_exists_pos.2 ⟨√2, by positivity, ?_, ?_⟩
  · rw [e, Real.cos_pi_div_four]
    linear_combination (-1 / 2 : ℝ) * h2
  · rw [e, Real.sin_pi_div_four]
    linear_combination (-1 / 2 : ℝ) * h2

/-! ### The two factors along the lower circle -/

/-- The denominator in the angle of `1 - w` along the lower circle is positive. -/
private theorem lowerDen_pos (t : ℝ) :
    0 < Real.sin t * Real.cos t + Real.sin t ^ 2 + 5 / 3 * Real.cos t ^ 2 := by
  nlinarith [sq_nonneg (Real.sin t + Real.cos t), sq_nonneg (Real.cos t),
    Real.sin_sq_add_cos_sq t]

/-- The real part of `1 + w` along the lower circle is positive. -/
private theorem lowerPlus_pos (τ : ℝ) :
    0 < 1 + cliffRe (Real.cos τ) (Real.sin τ) (-1) 0 := by
  unfold cliffRe
  linarith [Real.neg_one_le_cos τ, Real.sin_le_one τ]

/-- An angle of `1 - w` at the point of parameter `τ` of the lower circle. -/
private noncomputable def lowerMinusAngle (τ : ℝ) : ℝ :=
  (τ / 2 - π / 4 + Real.arctan
    ((-Real.sin (τ / 2) ^ 2 - 2 / 3 * Real.sin (τ / 2) * Real.cos (τ / 2)) /
      (Real.sin (τ / 2) * Real.cos (τ / 2) + Real.sin (τ / 2) ^ 2 +
        5 / 3 * Real.cos (τ / 2) ^ 2))) / (2 * π)

/-- An angle of `1 + w` at the point of parameter `τ` of the lower circle. -/
private noncomputable def lowerPlusAngle (τ : ℝ) : ℝ :=
  Real.arctan (cliffIm (Real.cos τ) (Real.sin τ) (-1) 0 /
    (1 + cliffRe (Real.cos τ) (Real.sin τ) (-1) 0)) / (2 * π)

/-- The angle of `1 - w` along the lower circle is continuous in the parameter. -/
private theorem continuous_lowerMinusAngle : Continuous lowerMinusAngle := by
  unfold lowerMinusAngle
  refine Continuous.div_const (Continuous.add (by fun_prop) (Real.continuous_arctan.comp
    (Continuous.div (by fun_prop) (by fun_prop) fun τ => (lowerDen_pos (τ / 2)).ne'))) _

/-- The angle of `1 + w` along the lower circle is continuous in the parameter. -/
private theorem continuous_lowerPlusAngle : Continuous lowerPlusAngle := by
  unfold lowerPlusAngle
  refine Continuous.div_const (Real.continuous_arctan.comp
    (Continuous.div ?_ ?_ fun τ => (lowerPlus_pos τ).ne')) _
  · unfold cliffIm
    fun_prop
  · unfold cliffRe
    fun_prop

/-- For `τ` in `(0, 2π)` the number `1 - w` at the point of parameter `τ` of the lower circle
has the angle `lowerMinusAngle τ`. -/
private theorem isAngle_lowerMinus {τ : ℝ} (hτ : τ ∈ Ioo 0 (2 * π)) :
    IsAngle (1 - cliffRe (Real.cos τ) (Real.sin τ) (-1) 0)
      (-cliffIm (Real.cos τ) (Real.sin τ) (-1) 0) (lowerMinusAngle τ) := by
  have hSC : Real.sin (τ / 2) ^ 2 + Real.cos (τ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hcos : Real.cos τ = 2 * Real.cos (τ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    congr 1
    ring
  have hsin : Real.sin τ = 2 * Real.sin (τ / 2) * Real.cos (τ / 2) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  have hS : 0 < Real.sin (τ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hτ.1]) (by linarith [hτ.2])
  have h1 := (isAngle_cos_sin (τ / 2)).mul isAngle_one_one.neg_right
  have h2 := isAngle_arctan
    (y := -Real.sin (τ / 2) ^ 2 - 2 / 3 * Real.sin (τ / 2) * Real.cos (τ / 2))
    (lowerDen_pos (τ / 2))
  have h3 := (h1.mul h2).smul (half_pos hS)
  unfold lowerMinusAngle
  convert h3 using 1
  · rw [cliffRe, hcos, hsin]
    linear_combination (-(5 / 6) * Real.sin (τ / 2) * Real.cos (τ / 2) -
      Real.sin (τ / 2) ^ 2 - 1) * hSC
  · rw [cliffIm, hsin]
    linear_combination (5 / 6 * Real.sin (τ / 2) * Real.cos (τ / 2)) * hSC
  · field_simp
    ring

/-- The number `1 + w` at the point of parameter `τ` of the lower circle has the angle
`lowerPlusAngle τ`. -/
private theorem isAngle_lowerPlus (τ : ℝ) :
    IsAngle (1 + cliffRe (Real.cos τ) (Real.sin τ) (-1) 0)
      (cliffIm (Real.cos τ) (Real.sin τ) (-1) 0) (lowerPlusAngle τ) :=
  isAngle_arctan (lowerPlus_pos τ)

/-- The angle of `1 - w` at the parameter `0`. -/
private theorem lowerMinusAngle_zero : lowerMinusAngle 0 = -1 / 8 := by
  have h : (-(0 : ℝ) ^ 2 - 2 / 3 * 0 * 1) / (0 * 1 + 0 ^ 2 + 5 / 3 * 1 ^ 2) = 0 := by norm_num
  rw [lowerMinusAngle, zero_div, Real.sin_zero, Real.cos_zero, h, Real.arctan_zero]
  field_simp
  ring

/-- The angle of `1 - w` at the parameter `π`. -/
private theorem lowerMinusAngle_pi : lowerMinusAngle π = 0 := by
  have h : (-(1 : ℝ) ^ 2 - 2 / 3 * 1 * 0) / (1 * 0 + 1 ^ 2 + 5 / 3 * 0 ^ 2) = -1 := by norm_num
  rw [lowerMinusAngle, Real.sin_pi_div_two, Real.cos_pi_div_two, h, Real.arctan_neg,
    Real.arctan_one]
  ring

/-- The angle of `1 - w` at the parameter `2π`. -/
private theorem lowerMinusAngle_two_pi : lowerMinusAngle (2 * π) = 3 / 8 := by
  have e : 2 * π / 2 = π := by ring
  have h : (-(0 : ℝ) ^ 2 - 2 / 3 * 0 * -1) / (0 * -1 + 0 ^ 2 + 5 / 3 * (-1) ^ 2) = 0 := by
    norm_num
  rw [lowerMinusAngle, e, Real.sin_pi, Real.cos_pi, h, Real.arctan_zero]
  field_simp
  ring

/-- The angle of `1 + w` vanishes where the sine of the parameter vanishes. -/
private theorem lowerPlusAngle_eq_zero {τ : ℝ} (h : Real.sin τ = 0) : lowerPlusAngle τ = 0 := by
  simp [lowerPlusAngle, cliffIm, h]

/-- Rotation and twist along the lower circle: the rotation goes from `0` through `1 / 8` to
`1 / 2`, the twist from `-1 / 8` through `-1 / 2` to `-5 / 8`. -/
theorem exists_cliffordLowerAngles :
    ∃ ϑ ψ : ℝ → ℝ, Continuous ϑ ∧ Continuous ψ ∧
      (∀ τ ∈ Ioo 0 (2 * π),
        IsAngle (cliffXA (Real.cos τ) (Real.sin τ) (-1) 0)
            (-cliffXB (Real.cos τ) (Real.sin τ) (-1) 0) (ϑ τ) ∧
          IsAngle (cliffN1 (Real.cos τ) (Real.sin τ) (-1) 0)
            (cliffN2 (Real.cos τ) (Real.sin τ) (-1) 0) (ψ τ)) ∧
      ϑ 0 = 0 ∧ ϑ π = 1 / 8 ∧ ϑ (2 * π) = 1 / 2 ∧
      ψ 0 = -1 / 8 ∧ ψ π = -1 / 2 ∧ ψ (2 * π) = -5 / 8 := by
  refine ⟨fun τ => 1 / 8 + lowerMinusAngle τ + -lowerPlusAngle τ,
    fun τ => -τ / (2 * π) + lowerMinusAngle τ + lowerPlusAngle τ,
    (continuous_const.add continuous_lowerMinusAngle).add continuous_lowerPlusAngle.neg,
    ((continuous_neg.div_const _).add continuous_lowerMinusAngle).add continuous_lowerPlusAngle,
    fun τ hτ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (isAngle_one_one.mul (isAngle_lowerMinus hτ)).mul (isAngle_lowerPlus τ).neg_right
    convert h using 1
    · unfold cliffXA
      ring
    · unfold cliffXB
      ring
  · have h := ((isAngle_cos_sin (-τ)).mul (isAngle_lowerMinus hτ)).mul (isAngle_lowerPlus τ)
    rw [Real.cos_neg, Real.sin_neg] at h
    convert h using 1
    · unfold cliffN1
      ring
    · unfold cliffN2
      ring
  · simp only [lowerMinusAngle_zero, lowerPlusAngle_eq_zero Real.sin_zero]
    norm_num
  · simp only [lowerMinusAngle_pi, lowerPlusAngle_eq_zero Real.sin_pi]
    norm_num
  · simp only [lowerMinusAngle_two_pi, lowerPlusAngle_eq_zero Real.sin_two_pi]
    norm_num
  · simp only [lowerMinusAngle_zero, lowerPlusAngle_eq_zero Real.sin_zero]
    norm_num
  · simp only [lowerMinusAngle_pi, lowerPlusAngle_eq_zero Real.sin_pi]
    field_simp
    ring
  · simp only [lowerMinusAngle_two_pi, lowerPlusAngle_eq_zero Real.sin_two_pi]
    field_simp
    ring

end Kuperberg
