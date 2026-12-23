import Mathlib.Analysis.Complex.Norm

/-!
# The accuracy of a scaled answer

The circuit for the Jones polynomial of an oriented plat closure estimates the real and the
imaginary part of the normalised value `z = V / d ^ (n - 1)` by sampling, and answers with a
dyadic number whose parts approximate the estimates multiplied by `D = d ^ (n - 1)`. This file
bounds the distance from that answer to `V = D * z`, in real numbers only.

* `JonesApproximation.norm_sub_ofReal_mul_lt`: parts within `η * D` of `D * x₁`, `D * x₂`, for
  estimates `x₁`, `x₂` within `ε` of the parts of `z`, give an answer within `2 * (η + ε) * D`.
* `JonesApproximation.norm_sub_ofReal_mul_lt_one_div`: with `η = 2 / 2 ^ e`, `ε = 1 / (4 * L)`,
  `256 * L ^ 2 ≤ 2 ^ e` and an accuracy `M < L`, the answer is within `1 / M * D`.
-/

namespace JonesApproximation

/-- A complex number `y` whose real and imaginary parts are within `η * D` of `D * x₁` and
`D * x₂`, where `x₁` and `x₂` are within `ε` of the real and imaginary parts of `z`, is within
`2 * (η + ε) * D` of `D * z`. -/
theorem norm_sub_ofReal_mul_lt {y z : ℂ} {D x₁ x₂ η ε : ℝ} (hD : 0 < D)
    (hre : |y.re - D * x₁| ≤ η * D) (him : |y.im - D * x₂| ≤ η * D)
    (h₁ : |x₁ - z.re| < ε) (h₂ : |x₂ - z.im| < ε) : ‖y - D * z‖ < 2 * (η + ε) * D := by
  have hr : (y - D * z).re = (y.re - D * x₁) + D * (x₁ - z.re) := by
    simp only [Complex.sub_re, Complex.re_ofReal_mul]
    ring
  have hi : (y - D * z).im = (y.im - D * x₂) + D * (x₂ - z.im) := by
    simp only [Complex.sub_im, Complex.im_ofReal_mul]
    ring
  have h := Complex.norm_le_abs_re_add_abs_im (y - D * z)
  rw [hr, hi] at h
  have a₁ := abs_add_le (y.re - D * x₁) (D * (x₁ - z.re))
  have a₂ := abs_add_le (y.im - D * x₂) (D * (x₂ - z.im))
  rw [abs_mul, abs_of_pos hD] at a₁ a₂
  have b₁ := mul_lt_mul_of_pos_left h₁ hD
  have b₂ := mul_lt_mul_of_pos_left h₂ hD
  linarith

/-- **The accuracy of the scaled answer.** If the real and imaginary parts of `y` are within
`2 / 2 ^ e * D` of `D * x₁` and `D * x₂`, the estimates `x₁` and `x₂` are within `1 / (4 * L)` of
the real and imaginary parts of `z`, and `256 * L ^ 2 ≤ 2 ^ e`, then for every accuracy
`1 ≤ M < L` the number `y` is within `1 / M * D` of `D * z`. -/
theorem norm_sub_ofReal_mul_lt_one_div {y z : ℂ} {D x₁ x₂ : ℝ} {e L M : ℕ} (hD : 0 < D)
    (he : 256 * L ^ 2 ≤ 2 ^ e) (hM : 1 ≤ M) (hML : M < L)
    (hre : |y.re - D * x₁| ≤ 2 / 2 ^ e * D) (him : |y.im - D * x₂| ≤ 2 / 2 ^ e * D)
    (h₁ : |x₁ - z.re| < 1 / (4 * L)) (h₂ : |x₂ - z.im| < 1 / (4 * L)) :
    ‖y - D * z‖ < 1 / M * D := by
  have h := norm_sub_ofReal_mul_lt hD hre him h₁ h₂
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hL : (M : ℝ) + 1 ≤ L := by exact_mod_cast hML
  have hL0 : (0 : ℝ) < L := by linarith
  have he' : (256 : ℝ) * L ^ 2 ≤ 2 ^ e := by exact_mod_cast he
  have h₃ : (2 : ℝ) / 2 ^ e ≤ 1 / (4 * L) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h₄ : 1 / (L : ℝ) ≤ 1 / M := one_div_le_one_div_of_le (by linarith) (by linarith)
  have h₅ : 2 * ((2 : ℝ) / 2 ^ e + 1 / (4 * L)) ≤ 1 / M := by
    have e₁ : 2 * (1 / (4 * (L : ℝ)) + 1 / (4 * L)) = 1 / L := by
      field_simp
      ring
    linarith
  exact h.trans_le (mul_le_mul_of_nonneg_right h₅ hD.le)

end JonesApproximation
