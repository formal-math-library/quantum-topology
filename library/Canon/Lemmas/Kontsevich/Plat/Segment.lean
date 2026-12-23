/-
Complex numbers that are not opposite: convex combinations that do not vanish.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# Complex numbers that are not opposite

Two points of the plane move along segments without meeting as long as their differences at the
two ends of the segments are not opposite, that is, as long as no convex combination of the two
differences vanishes.  This holds when the real parts, or the imaginary parts, of the two
differences have the same strict sign.

## Main results

* `Kontsevich.LinkInvariance.convex_ne_zero_of_re`,
  `Kontsevich.LinkInvariance.convex_ne_zero_of_im`: two complex numbers whose real parts, or whose
  imaginary parts, have the same strict sign are not opposite.
-/

namespace Kontsevich

namespace LinkInvariance

/-- A convex combination of two real numbers with the same strict sign does not vanish. -/
theorem convex_ne_zero_of_mul_pos {x y : ℝ} (h : 0 < x * y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : a * x + b * y ≠ 0 := by
  rcases mul_pos_iff.1 h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have h1 : 0 ≤ a * x := mul_nonneg ha hx.le
    have h2 : 0 ≤ b * y := mul_nonneg hb hy.le
    rcases eq_or_lt_of_le ha with h0 | h0
    · have hb1 : b = 1 := by linarith
      subst h0 hb1
      simpa using hy.ne'
    · have := mul_pos h0 hx
      linarith
  · have h1 : a * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hx.le
    have h2 : b * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hy.le
    rcases eq_or_lt_of_le ha with h0 | h0
    · have hb1 : b = 1 := by linarith
      subst h0 hb1
      simpa using hy.ne
    · have := mul_neg_of_pos_of_neg h0 hx
      linarith

/-- Two complex numbers whose real parts have the same strict sign are not opposite: no convex
combination of them vanishes. -/
theorem convex_ne_zero_of_re {d₀ d₁ : ℂ} (h : 0 < d₀.re * d₁.re) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : a • d₀ + b • d₁ ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at h1
  exact convex_ne_zero_of_mul_pos h ha hb hab h1

/-- Two complex numbers whose imaginary parts have the same strict sign are not opposite: no
convex combination of them vanishes. -/
theorem convex_ne_zero_of_im {d₀ d₁ : ℂ} (h : 0 < d₀.im * d₁.im) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : a • d₀ + b • d₁ ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at h1
  exact convex_ne_zero_of_mul_pos h ha hb hab h1

end LinkInvariance

end Kontsevich
