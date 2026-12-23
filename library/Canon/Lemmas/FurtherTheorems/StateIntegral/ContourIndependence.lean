/-
State integrals with a real quadratic form do not depend on their contour.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.ContourChange
import Canon.Lemmas.FurtherTheorems.StateIntegral.SectorBound
import Canon.Lemmas.FurtherNotions.Agreement.FaddeevEquations

/-!
# State integrals with a real quadratic form do not depend on their contour

The contour of a state integral is a product of lines above the real line and below the poles of the
quantum dilogarithm, and the ends of the lines may be turned up.  If the quadratic form is real, the
integrals over any two contours over which the integrand is integrable agree.

## Main results

* `Supplements.StateIntegral.integral_stateIntegral_eq`: the integrals over two contours agree.
-/

noncomputable section

open Complex Filter Finset MeasureTheory Topology

open scoped Matrix Real

namespace Supplements.StateIntegral

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {B : ι → ℕ} {b : ℂ} {e₀ d₀ e₁ d₁ : ι → ℝ}

/-- The growth of the quantum dilogarithm below finitely many lines with turned up ends. -/
theorem exists_growsAsDilog (hb : 0 < b.re) {e d : ι → ℝ} (h : ∀ j, 0 ≤ d j ∧
    d j * |b.im| < b.re ∧ e j + d j * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) :
    ∃ C, GrowsAsDilog (faddeevPhiC b) {x | 0 ≤ x.im ∧ ∃ j, x.im ≤ e j + d j * |x.re|} C := by
  choose C hC using fun j =>
    StateIntegral.exists_abs_log_norm_faddeevPhiC_le hb (h j).1 (h j).2.1 (h j).2.2
  refine ⟨∑ j, |C j|, fun x ⟨hx0, j, hx⟩ => ⟨?_, ?_, ?_⟩⟩
  · exact FurtherNotions.differentiableAt_faddeevPhiC_right hb
      (StateIntegral.ne_pole hb (h j).1 (h j).2.1 (h j).2.2 hx)
  · exact StateIntegral.faddeevPhiC_ne_zero hb (h j).1 (h j).2.1 (h j).2.2 hx0 hx
  · have h1 := (hC j).self_of_nhds x hx0 hx
    rw [mul_assoc] at h1
    exact h1.trans ((le_abs_self _).trans
      (single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (mem_univ j)))

/-- **State integrals do not depend on their contour.**  If the quadratic form is real, then the
integrals over any two contours over which the integrand is integrable agree. -/
theorem integral_stateIntegral_eq (hb : 0 < b.re) {c : ι → ℂ}
    (h₀ : ∀ j, 0 < e₀ j ∧ 0 ≤ d₀ j ∧ d₀ j * |b.im| < b.re ∧
      e₀ j + d₀ j * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2)
    (h₁ : ∀ j, 0 < e₁ j ∧ 0 ≤ d₁ j ∧ d₁ j * |b.im| < b.re ∧
      e₁ j + d₁ j * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2)
    (i₀ : Integrable fun t => dilogIntegrand (faddeevPhiC b) A B c (contourPoint e₀ d₀ t))
    (i₁ : Integrable fun t => dilogIntegrand (faddeevPhiC b) A B c (contourPoint e₁ d₁ t)) :
    ∫ t, dilogIntegrand (faddeevPhiC b) A B c (contourPoint e₀ d₀ t) *
        ∏ j, (1 + d₀ j * ((t j).sign : ℝ) * I) =
      ∫ t, dilogIntegrand (faddeevPhiC b) A B c (contourPoint e₁ d₁ t) *
        ∏ j, (1 + d₁ j * ((t j).sign : ℝ) * I) := by
  -- the contours may be moved up a little
  have h2 {e d : ι → ℝ} (h : ∀ j, 0 < e j ∧ 0 ≤ d j ∧ d j * |b.im| < b.re ∧
      e j + d j * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, r ≤ e j ∧
        e j + r * (1 + d j) + d j * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2 := by
    refine Filter.eventually_all.2 fun j => ((eventually_le_nhds (h j).1).filter_mono
      nhdsWithin_le_nhds).and (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_)
    refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
    linarith [(h j).2.2.2]
  obtain ⟨r, ⟨h3, h4⟩, hr⟩ := (((h2 h₀).and (h2 h₁)).and self_mem_nhdsWithin).exists
  obtain ⟨C₀, hC₀⟩ := exists_growsAsDilog hb (e := fun j => e₀ j + r * (1 + d₀ j)) (d := d₀)
    fun j => ⟨(h₀ j).2.1, (h₀ j).2.2.1, (h3 j).2⟩
  obtain ⟨C₁, hC₁⟩ := exists_growsAsDilog hb (e := fun j => e₁ j + r * (1 + d₁ j)) (d := d₁)
    fun j => ⟨(h₁ j).2.1, (h₁ j).2.2.1, (h4 j).2⟩
  have hC : GrowsAsDilog (faddeevPhiC b)
      ({x | 0 ≤ x.im ∧ ∃ j, x.im ≤ e₀ j + r * (1 + d₀ j) + d₀ j * |x.re|} ∪
        {x | 0 ≤ x.im ∧ ∃ j, x.im ≤ e₁ j + r * (1 + d₁ j) + d₁ j * |x.re|}) (max C₀ C₁) := by
    rintro x (hx | hx)
    · exact ⟨(hC₀ x hx).1, (hC₀ x hx).2.1, (hC₀ x hx).2.2.trans (le_max_left _ _)⟩
    · exact ⟨(hC₁ x hx).1, (hC₁ x hx).2.1, (hC₁ x hx).2.2.trans (le_max_right _ _)⟩
  refine integral_contourPoint_eq hC (fun x hx => hx.elim And.left And.left) hr ?_ i₀ i₁
  intro κ hκ t j x hx
  have h5 := (abs_re_le_norm _).trans hx
  have h6 := (abs_im_le_norm _).trans hx
  have h7 : (contourPoint (e₀ + κ • (e₁ - e₀)) (d₀ + κ • (d₁ - d₀)) t j).re = t j := by
    simp [contourPoint]
  have h8 : (contourPoint (e₀ + κ • (e₁ - e₀)) (d₀ + κ • (d₁ - d₀)) t j).im =
      (1 - κ) * (e₀ j + d₀ j * |t j|) + κ * (e₁ j + d₁ j * |t j|) := by
    simp [contourPoint]
    ring
  rw [sub_re, h7] at h5
  rw [sub_im, h8] at h6
  obtain ⟨h9, h10⟩ := abs_le.1 h6
  have h11 : |t j| ≤ |x.re| + r := by
    have := abs_sub_abs_le_abs_sub (t j) x.re
    rw [abs_sub_comm] at this
    linarith
  have h12 := abs_nonneg (t j)
  have hκ1 := sub_nonneg.2 hκ.2
  have h13 : 0 ≤ x.im := by
    have h14 := mul_le_mul_of_nonneg_left (h3 j).1 hκ1
    have h15 := mul_le_mul_of_nonneg_left (h4 j).1 hκ.1
    have h16 := mul_nonneg hκ1 (mul_nonneg (h₀ j).2.1 h12)
    have h17 := mul_nonneg hκ.1 (mul_nonneg (h₁ j).2.1 h12)
    linarith
  have h14 := mul_le_mul_of_nonneg_left h11 (h₀ j).2.1
  have h15 := mul_le_mul_of_nonneg_left h11 (h₁ j).2.1
  rcases le_total (e₀ j + d₀ j * |t j|) (e₁ j + d₁ j * |t j|) with h | h
  · have := mul_le_mul_of_nonneg_left h hκ1
    exact .inr ⟨h13, j, by linarith⟩
  · have := mul_le_mul_of_nonneg_left h hκ.1
    exact .inl ⟨h13, j, by linarith⟩

end Supplements.StateIntegral
