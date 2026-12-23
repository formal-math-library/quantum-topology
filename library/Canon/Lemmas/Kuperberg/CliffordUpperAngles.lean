/-
A framing of the 3-sphere for the standard Heegaard diagram of genus one: the rotation and the
twist along the upper circle.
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

/-! ### Angles of products, multiples and special vectors -/

/-- The angles of two plane vectors add up to an angle of their product as complex numbers. -/
private theorem isAngle_mul {x₁ y₁ a₁ x₂ y₂ a₂ : ℝ} (h₁ : IsAngle x₁ y₁ a₁)
    (h₂ : IsAngle x₂ y₂ a₂) :
    IsAngle (x₁ * x₂ - y₁ * y₂) (x₁ * y₂ + y₁ * x₂) (a₁ + a₂) := by
  obtain ⟨e₁, p₁⟩ := h₁
  obtain ⟨e₂, p₂⟩ := h₂
  have e : 2 * π * (a₁ + a₂) = 2 * π * a₁ + 2 * π * a₂ := by ring
  unfold IsAngle
  rw [e, Real.sin_add, Real.cos_add]
  constructor
  · linear_combination
      (x₂ * Real.cos (2 * π * a₂) + y₂ * Real.sin (2 * π * a₂)) * e₁ +
        (x₁ * Real.cos (2 * π * a₁) + y₁ * Real.sin (2 * π * a₁)) * e₂
  · have e3 : (x₁ * x₂ - y₁ * y₂) *
          (Real.cos (2 * π * a₁) * Real.cos (2 * π * a₂) -
            Real.sin (2 * π * a₁) * Real.sin (2 * π * a₂)) +
        (x₁ * y₂ + y₁ * x₂) *
          (Real.sin (2 * π * a₁) * Real.cos (2 * π * a₂) +
            Real.cos (2 * π * a₁) * Real.sin (2 * π * a₂)) =
        (x₁ * Real.cos (2 * π * a₁) + y₁ * Real.sin (2 * π * a₁)) *
          (x₂ * Real.cos (2 * π * a₂) + y₂ * Real.sin (2 * π * a₂)) := by
      linear_combination
        (-(x₂ * Real.sin (2 * π * a₂) - y₂ * Real.cos (2 * π * a₂))) * e₁
    rw [e3]
    exact mul_pos p₁ p₂

/-- A positive multiple of a plane vector has the same angles. -/
private theorem isAngle_smul {x y a r : ℝ} (hr : 0 < r) (h : IsAngle x y a) :
    IsAngle (r * x) (r * y) a := by
  obtain ⟨e, p⟩ := h
  refine ⟨by linear_combination r * e, ?_⟩
  have e2 : r * x * Real.cos (2 * π * a) + r * y * Real.sin (2 * π * a) =
      r * (x * Real.cos (2 * π * a) + y * Real.sin (2 * π * a)) := by ring
  rw [e2]
  exact mul_pos hr p

/-- A plane vector with positive first coordinate has the angle `arctan (y / x) / (2 π)`. -/
private theorem isAngle_arctan {x y : ℝ} (hx : 0 < x) :
    IsAngle x y (Real.arctan (y / x) / (2 * π)) := by
  have hπ : 0 < π := Real.pi_pos
  have e : 2 * π * (Real.arctan (y / x) / (2 * π)) = Real.arctan (y / x) := by field_simp
  have hs : 0 < √(1 + (y / x) ^ 2) := Real.sqrt_pos.2 (by positivity)
  unfold IsAngle
  rw [e, Real.sin_arctan, Real.cos_arctan]
  constructor
  · field_simp
  · have e2 : x * (1 / √(1 + (y / x) ^ 2)) + y * (y / x / √(1 + (y / x) ^ 2)) =
        (x ^ 2 + y ^ 2) / (x * √(1 + (y / x) ^ 2)) := by
      field_simp
    rw [e2]
    positivity

/-- The plane vector `(-1, 1)` has the angle `3 / 8`. -/
private theorem isAngle_neg_one_one : IsAngle (-1) 1 (3 / 8) := by
  have e : 2 * π * (3 / 8) = π - π / 4 := by ring
  have h2 : (0 : ℝ) < √2 := by positivity
  unfold IsAngle
  rw [e, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
  constructor
  · ring
  · linarith

/-- The unit vector `(cos β, sin β)` has the angle `β / (2 π)`. -/
private theorem isAngle_cos_sin (β : ℝ) :
    IsAngle (Real.cos β) (Real.sin β) (β / (2 * π)) := by
  have hπ : 0 < π := Real.pi_pos
  have e : 2 * π * (β / (2 * π)) = β := by field_simp
  unfold IsAngle
  rw [e]
  refine ⟨by ring, ?_⟩
  nlinarith [Real.cos_sq_add_sin_sq β]

/-! ### The two factors `1 - w` and `1 + w` along the upper circle -/

/-- The real part of `√2 (1 + w) / sin (τ / 2)`, turned back by the angle `3 π / 4 - τ / 2`. -/
private noncomputable def upperRe (τ : ℝ) : ℝ :=
  Real.sin (τ / 2) ^ 2 - Real.sin (τ / 2) * Real.cos (τ / 2) + 5 / 3 * Real.cos (τ / 2) ^ 2

/-- The imaginary part of `√2 (1 + w) / sin (τ / 2)`, turned back by `3 π / 4 - τ / 2`. -/
private noncomputable def upperIm (τ : ℝ) : ℝ :=
  -Real.sin (τ / 2) ^ 2 + 2 / 3 * Real.sin (τ / 2) * Real.cos (τ / 2)

/-- The function `upperRe` is positive: a positive definite form in `sin` and `cos`. -/
private theorem upperRe_pos (τ : ℝ) : 0 < upperRe τ := by
  unfold upperRe
  nlinarith [Real.sin_sq_add_cos_sq (τ / 2), sq_nonneg (Real.sin (τ / 2) - Real.cos (τ / 2)),
    sq_nonneg (Real.cos (τ / 2))]

/-- The continuous angle of `1 + w` along the upper circle. -/
private noncomputable def upperPlus (τ : ℝ) : ℝ :=
  Real.arctan (upperIm τ / upperRe τ) / (2 * π) + 3 / 8 + -(τ / 2) / (2 * π)

/-- The continuous angle of `1 - w` along the upper circle. -/
private noncomputable def upperMinus (τ : ℝ) : ℝ :=
  Real.arctan (-cliffIm (-1) 0 (Real.cos τ) (Real.sin τ) /
    (1 - cliffRe (-1) 0 (Real.cos τ) (Real.sin τ))) / (2 * π)

/-- The real part of `1 - w` is positive along the upper circle. -/
private theorem one_sub_cliffRe_pos (τ : ℝ) :
    0 < 1 - cliffRe (-1) 0 (Real.cos τ) (Real.sin τ) := by
  unfold cliffRe
  linarith [Real.neg_one_le_cos τ, Real.neg_one_le_sin τ]

/-- The function `upperPlus` is continuous. -/
private theorem continuous_upperPlus : Continuous upperPlus := by
  have hR : Continuous upperRe := by
    unfold upperRe
    fun_prop
  have hI : Continuous upperIm := by
    unfold upperIm
    fun_prop
  have h := Real.continuous_arctan.comp (hI.div hR fun τ => (upperRe_pos τ).ne')
  unfold upperPlus
  fun_prop

/-- The function `upperMinus` is continuous. -/
private theorem continuous_upperMinus : Continuous upperMinus := by
  have hR : Continuous fun τ : ℝ => 1 - cliffRe (-1) 0 (Real.cos τ) (Real.sin τ) := by
    unfold cliffRe
    fun_prop
  have hI : Continuous fun τ : ℝ => -cliffIm (-1) 0 (Real.cos τ) (Real.sin τ) := by
    unfold cliffIm
    fun_prop
  have h := Real.continuous_arctan.comp (hI.div hR fun τ => (one_sub_cliffRe_pos τ).ne')
  unfold upperMinus
  fun_prop

/-- The number `upperMinus τ` is an angle of `1 - w` on the upper circle, for every `τ`. -/
private theorem isAngle_upperMinus (τ : ℝ) :
    IsAngle (1 - cliffRe (-1) 0 (Real.cos τ) (Real.sin τ))
      (-cliffIm (-1) 0 (Real.cos τ) (Real.sin τ)) (upperMinus τ) :=
  isAngle_arctan (one_sub_cliffRe_pos τ)

/-- The number `upperPlus τ` is an angle of `1 + w` on the upper circle, for `τ` in `(0, 2π)`. -/
private theorem isAngle_upperPlus {τ : ℝ} (hτ : τ ∈ Ioo 0 (2 * π)) :
    IsAngle (1 + cliffRe (-1) 0 (Real.cos τ) (Real.sin τ))
      (cliffIm (-1) 0 (Real.cos τ) (Real.sin τ)) (upperPlus τ) := by
  have hS : 0 < Real.sin (τ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hτ.1]) (by linarith [hτ.2])
  have hSC := Real.sin_sq_add_cos_sq (τ / 2)
  have hc : Real.cos τ = 2 * Real.cos (τ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    congr 1
    ring
  have hs : Real.sin τ = 2 * Real.sin (τ / 2) * Real.cos (τ / 2) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  have h := isAngle_smul (half_pos hS)
    (isAngle_mul (isAngle_mul (isAngle_arctan (y := upperIm τ) (upperRe_pos τ))
      isAngle_neg_one_one) (isAngle_cos_sin (-(τ / 2))))
  rw [Real.cos_neg, Real.sin_neg] at h
  have hx : 1 + cliffRe (-1) 0 (Real.cos τ) (Real.sin τ) =
      Real.sin (τ / 2) / 2 * ((upperRe τ * -1 - upperIm τ * 1) * Real.cos (τ / 2) -
        (upperRe τ * 1 + upperIm τ * -1) * -Real.sin (τ / 2)) := by
    rw [hc, hs]
    unfold cliffRe upperRe upperIm
    linear_combination
      (-(1 + Real.sin (τ / 2) ^ 2 - 5 / 6 * Real.sin (τ / 2) * Real.cos (τ / 2))) * hSC
  have hy : cliffIm (-1) 0 (Real.cos τ) (Real.sin τ) =
      Real.sin (τ / 2) / 2 * ((upperRe τ * -1 - upperIm τ * 1) * -Real.sin (τ / 2) +
        (upperRe τ * 1 + upperIm τ * -1) * Real.cos (τ / 2)) := by
    rw [hs]
    unfold cliffIm upperRe upperIm
    linear_combination (-(5 / 6 * Real.sin (τ / 2) * Real.cos (τ / 2))) * hSC
  rw [hx, hy]
  exact h

/-! ### The rotation and the twist -/

/-- Rotation and twist along the upper circle: the rotation goes from `0` through `3 / 8` to
`1 / 2`, the twist from `3 / 8` through `1 / 2` to `7 / 8`. -/
theorem exists_cliffordUpperAngles :
    ∃ ϑ ψ : ℝ → ℝ, Continuous ϑ ∧ Continuous ψ ∧
      (∀ τ ∈ Ioo 0 (2 * π),
        IsAngle (cliffXB (-1) 0 (Real.cos τ) (Real.sin τ))
            (cliffXA (-1) 0 (Real.cos τ) (Real.sin τ)) (ϑ τ) ∧
          IsAngle (cliffN1 (-1) 0 (Real.cos τ) (Real.sin τ))
            (cliffN2 (-1) 0 (Real.cos τ) (Real.sin τ)) (ψ τ)) ∧
      ϑ 0 = 0 ∧ ϑ π = 3 / 8 ∧ ϑ (2 * π) = 1 / 2 ∧
      ψ 0 = 3 / 8 ∧ ψ π = 1 / 2 ∧ ψ (2 * π) = 7 / 8 := by
  have hπ : 0 < π := Real.pi_pos
  have hm0 : upperMinus 0 = 0 := by simp [upperMinus, cliffIm]
  have hmπ : upperMinus π = 0 := by simp [upperMinus, cliffIm]
  have hm2 : upperMinus (2 * π) = 0 := by simp [upperMinus, cliffIm]
  have hp0 : upperPlus 0 = 3 / 8 := by simp [upperPlus, upperIm]
  have hpπ : upperPlus π = 0 := by
    have e1 : upperIm π / upperRe π = -1 := by simp [upperIm, upperRe]
    unfold upperPlus
    rw [e1, Real.arctan_neg, Real.arctan_one]
    field_simp
    ring
  have hp2 : upperPlus (2 * π) = -1 / 8 := by
    have e1 : upperIm (2 * π) / upperRe (2 * π) = 0 := by simp [upperIm]
    unfold upperPlus
    rw [e1, Real.arctan_zero]
    field_simp
    ring
  refine ⟨fun τ => 3 / 8 + upperMinus τ + -upperPlus τ,
    fun τ => τ / (2 * π) + upperMinus τ + upperPlus τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.add continuous_upperMinus).add continuous_upperPlus.neg
  · exact ((continuous_id.div_const _).add continuous_upperMinus).add continuous_upperPlus
  · intro τ hτ
    have hm := isAngle_upperMinus τ
    have hp := isAngle_upperPlus hτ
    constructor
    · have h := isAngle_mul (isAngle_mul isAngle_neg_one_one hm) hp.neg_right
      have hx : cliffXB (-1) 0 (Real.cos τ) (Real.sin τ) =
          (-1 * (1 - cliffRe (-1) 0 (Real.cos τ) (Real.sin τ)) -
              1 * -cliffIm (-1) 0 (Real.cos τ) (Real.sin τ)) *
            (1 + cliffRe (-1) 0 (Real.cos τ) (Real.sin τ)) -
          (-1 * -cliffIm (-1) 0 (Real.cos τ) (Real.sin τ) +
              1 * (1 - cliffRe (-1) 0 (Real.cos τ) (Real.sin τ))) *
            -cliffIm (-1) 0 (Real.cos τ) (Real.sin τ) := by
        unfold cliffXB
        ring
      have hy : cliffXA (-1) 0 (Real.cos τ) (Real.sin τ) =
          (-1 * (1 - cliffRe (-1) 0 (Real.cos τ) (Real.sin τ)) -
              1 * -cliffIm (-1) 0 (Real.cos τ) (Real.sin τ)) *
            -cliffIm (-1) 0 (Real.cos τ) (Real.sin τ) +
          (-1 * -cliffIm (-1) 0 (Real.cos τ) (Real.sin τ) +
              1 * (1 - cliffRe (-1) 0 (Real.cos τ) (Real.sin τ))) *
            (1 + cliffRe (-1) 0 (Real.cos τ) (Real.sin τ)) := by
        unfold cliffXA
        ring
      rw [hx, hy]
      exact h
    · have h := isAngle_mul (isAngle_mul (isAngle_cos_sin τ) hm) hp
      have hx : cliffN1 (-1) 0 (Real.cos τ) (Real.sin τ) =
          (Real.cos τ * (1 - cliffRe (-1) 0 (Real.cos τ) (Real.sin τ)) -
              Real.sin τ * -cliffIm (-1) 0 (Real.cos τ) (Real.sin τ)) *
            (1 + cliffRe (-1) 0 (Real.cos τ) (Real.sin τ)) -
          (Real.cos τ * -cliffIm (-1) 0 (Real.cos τ) (Real.sin τ) +
              Real.sin τ * (1 - cliffRe (-1) 0 (Real.cos τ) (Real.sin τ))) *
            cliffIm (-1) 0 (Real.cos τ) (Real.sin τ) := by
        unfold cliffN1
        ring
      have hy : cliffN2 (-1) 0 (Real.cos τ) (Real.sin τ) =
          (Real.cos τ * (1 - cliffRe (-1) 0 (Real.cos τ) (Real.sin τ)) -
              Real.sin τ * -cliffIm (-1) 0 (Real.cos τ) (Real.sin τ)) *
            cliffIm (-1) 0 (Real.cos τ) (Real.sin τ) +
          (Real.cos τ * -cliffIm (-1) 0 (Real.cos τ) (Real.sin τ) +
              Real.sin τ * (1 - cliffRe (-1) 0 (Real.cos τ) (Real.sin τ))) *
            (1 + cliffRe (-1) 0 (Real.cos τ) (Real.sin τ)) := by
        unfold cliffN2
        ring
      rw [hx, hy]
      exact h
  · show 3 / 8 + upperMinus 0 + -upperPlus 0 = 0
    rw [hm0, hp0]
    ring
  · show 3 / 8 + upperMinus π + -upperPlus π = 3 / 8
    rw [hmπ, hpπ]
    ring
  · show 3 / 8 + upperMinus (2 * π) + -upperPlus (2 * π) = 1 / 2
    rw [hm2, hp2]
    ring
  · show 0 / (2 * π) + upperMinus 0 + upperPlus 0 = 3 / 8
    rw [hm0, hp0]
    ring
  · show π / (2 * π) + upperMinus π + upperPlus π = 1 / 2
    have e : π / (2 * π) = 1 / 2 := by field_simp
    rw [hmπ, hpπ, e]
    ring
  · show 2 * π / (2 * π) + upperMinus (2 * π) + upperPlus (2 * π) = 7 / 8
    have e : 2 * π / (2 * π) = 1 := by field_simp
    rw [hm2, hp2, e]
    ring

end Kuperberg
