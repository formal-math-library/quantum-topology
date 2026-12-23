/-
The one-dimensional integrals of the figure-eight knot do not depend on the line.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightLine
import Canon.Lemmas.FurtherTheorems.StateIntegral.PlaneIntegral

/-!
# The integrals of the figure-eight knot over different lines

For a parameter `b` with positive real part that is not real, the integrals of the one-dimensional
integrand over all lines at which they converge absolutely are equal.

## Main results

* `FurtherTheorems.StateIntegral.FigureEight.integral_lineIntegrand_congr`: the integrals over two
  lines.
-/

noncomputable section

open Complex MeasureTheory AndersenKashaev

open scoped Real

namespace FurtherTheorems.StateIntegral.FigureEight

variable {b : ℂ} {l m : Bool → ℤ}

/-- The heights of the lines over which the one-dimensional integrand is integrated. -/
def heights (b : ℂ) (l m : Bool → ℤ) : Set ℝ :=
  let ω : Bool → ℂ := fun j => frequency b (l j) (m j)
  {y | -(ω false).re < y ∧ (ω false - ω true).re < y ∧ y < ((b + b⁻¹) / 2).re ∧
    y < ((b + b⁻¹) / 2 - ω true).re}

theorem frequency_inv (b : ℂ) (l m : ℤ) : frequency b⁻¹ (-m) (-l) = frequency b l m := by
  simp only [frequency, div_inv_eq_mul]
  push_cast
  ring

/-- The integral over a line does not depend on its height. -/
theorem integral_lineIntegrand_congr (hb : 0 < b.re) (him : b.im ≠ 0) {y y' : ℝ}
    (h : y ∈ heights b l m) (h' : y' ∈ heights b l m) :
    ∫ t : ℝ, lineIntegrand b l m (t + y * I) = ∫ t : ℝ, lineIntegrand b l m (t + y' * I) := by
  have key {b : ℂ} (hb : 0 < b.re) (him : 0 < b.im) {l m : Bool → ℤ} (h : y ∈ heights b l m)
      (h' : y' ∈ heights b l m) :
      ∫ t : ℝ, lineIntegrand b l m (t + y * I) = ∫ t : ℝ, lineIntegrand b l m (t + y' * I) := by
    obtain ⟨N, hN⟩ := exists_integral_lineIntegrand_eq hb him h.1 h.2.1 h.2.2.1 h.2.2.2 rfl rfl
    obtain ⟨N', hN'⟩ := exists_integral_lineIntegrand_eq hb him h'.1 h'.2.1 h'.2.2.1 h'.2.2.2 rfl
      rfl
    rw [hN (max N N') (by simp) (max N N') (by simp),
      hN' (max N N') (by simp) (max N N') (by simp)]
  rcases him.lt_or_gt with him | him
  · have e : lineIntegrand b⁻¹ (-m) (-l) = lineIntegrand b l m := by
      funext x
      simp [lineIntegrand, frequency_inv, faddeevPhiC_inv_of_re_pos hb]
    have e' : heights b⁻¹ (-m) (-l) = heights b l m := by
      simp [heights, frequency_inv, add_comm]
    have him' : 0 < b⁻¹.im := by
      rw [inv_im]
      exact div_pos (neg_pos.2 him) (normSq_pos.2 (Complex.ne_zero_of_re_pos hb))
    rw [← e]
    exact key (inv_re_pos hb) him' (e' ▸ h) (e' ▸ h')
  · exact key hb him h h'

/-- The heights of the planes over which the state integral converges give those of the lines. -/
theorem apply_false_mem_heights {ε : Bool → ℝ} (hε : ε ∈ planeHeights b l m) :
    ε false ∈ heights b l m := by
  obtain ⟨h0, h1⟩ := hε
  obtain ⟨⟨h2, h3⟩, h4, h5⟩ := Bool.forall_bool.1 h0
  obtain ⟨⟨h6, h7⟩, h8, h9⟩ := Bool.forall_bool.1 h1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [sub_re, re_half] <;> linarith

end FurtherTheorems.StateIntegral.FigureEight

end
