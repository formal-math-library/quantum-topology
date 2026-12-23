/-
The equation `∂g/∂s + i ∂g/∂t = h` on the strip, with imaginary values on one edge and real values
on the other.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.FloerAnalysis.NICE.RegularTest
import Canon.Lemmas.FloerAnalysis.TR.InjectivePoints

/-!
# The scalar equation with turned edges

The function `i exp (π i (s + i t) / 2)` is holomorphic without zeros, imaginary on the edge `s = 0`
and real on the edge `s = 1`.  So it carries the solutions with real values on both edges to those
with imaginary values on the first edge and real values on the second.

## Main results

* `FurtherProofs.FloerNaturality.exists_turnedSolution`
-/

open scoped ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **The scalar equation with turned edges.** -/
theorem exists_turnedSolution {h : ℝ × ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hs : tsupport h ⊆ openStrip) :
    ∃ (g : ℝ × ℝ → ℂ) (U : Set (ℝ × ℝ)), IsOpen U ∧ strip ⊆ U ∧ ContDiffOn ℝ ∞ g U ∧
      (∀ q ∈ openStrip, fderiv ℝ g q (1, 0) + Complex.I * fderiv ℝ g q (0, 1) = h q) ∧
      (∀ t : ℝ, (g (0, t)).re = 0) ∧ (∀ t : ℝ, (g (1, t)).im = 0) ∧
      ∃ C k : ℝ, 0 < k ∧ ∀ q ∈ strip, ‖g q‖ ≤ C * Real.exp (-k * |q.2|) := by
  set L : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have hL : ∀ q : ℝ × ℝ, L q = q.1 + q.2 * Complex.I := fun q =>
    Complex.equivRealProd_symm_apply q
  set a : ℂ := Real.pi / 2 * Complex.I with ha
  set c : ℝ × ℝ → ℂ := fun q => Complex.I * Complex.exp (a * L q) with hcdef
  have hcs : ContDiff ℝ ∞ c :=
    contDiff_const.mul ((contDiff_const.mul L.contDiff).cexp)
  have hc0 : ∀ q, c q ≠ 0 := fun q => mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
  have hcd : ∀ q v, fderiv ℝ c q v = a * L v * c q := fun q v => by
    have h1 : HasFDerivAt c (Complex.I • (Complex.exp (a * L q) • (a • L))) q :=
      (((L.hasFDerivAt).const_mul a).cexp).const_mul Complex.I
    rw [h1.fderiv]
    simp [hcdef]
    ring
  obtain ⟨M, hM, heq, hedge, C, hC⟩ := NICE.exists_strip_dbar_eq (F := fun q => (c q)⁻¹ * h q)
    ((hcs.inv hc0).mul hh) hc.mul_left ((tsupport_mul_subset_right).trans hs)
  have hd : ∀ q v, fderiv ℝ (fun q => c q * M q) q v =
      c q * fderiv ℝ M q v + M q * (a * L v * c q) := fun q v => by
    rw [fderiv_fun_mul (hcs.differentiable (by simp) q) (hM.differentiable (by simp) q)]
    simp [hcd]
  refine ⟨fun q => c q * M q, univ, isOpen_univ, subset_univ _, (hcs.mul hM).contDiffOn,
    fun q hq => ?_, fun t => ?_, fun t => ?_, C, Real.pi / 2, by positivity, fun q _ => ?_⟩
  · have h1 := heq q (Ioo_subset_Icc_self hq.1)
    rw [hd, hd, show L (1, 0) = 1 by simp [hL], show L (0, 1) = Complex.I by simp [hL]]
    have h2 : c q * ((c q)⁻¹ * h q) = h q := by field_simp [hc0 q]
    linear_combination c q * h1 + h2 + M q * a * c q * Complex.I_mul_I
  · have h1 : c (0, t) = Complex.I * Real.exp (-(Real.pi / 2 * t)) := by
      have h2 : a * L (0, t) = (-(Real.pi / 2 * t) : ℝ) := by
        rw [hL, ha]
        push_cast
        linear_combination (Real.pi / 2 * t : ℂ) * Complex.I_mul_I
      rw [hcdef, Complex.ofReal_exp, ← h2]
    simp [h1, (hedge t).1, -Complex.ofReal_exp]
  · have h1 : c (1, t) = -Real.exp (-(Real.pi / 2 * t)) := by
      have h2 : a * L (1, t) = Real.pi / 2 * Complex.I + (-(Real.pi / 2 * t) : ℝ) := by
        rw [hL, ha]
        push_cast
        linear_combination (Real.pi / 2 * t : ℂ) * Complex.I_mul_I
      rw [hcdef, Complex.ofReal_exp]
      beta_reduce
      rw [h2, Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← mul_assoc, Complex.I_mul_I,
        neg_one_mul]
    simp [h1, (hedge t).2, -Complex.ofReal_exp]
  · have h1 : ‖c q‖ = Real.exp (-(Real.pi / 2 * q.2)) := by
      simp [hcdef, ha, hL, Complex.norm_exp]
    have h2 := hC q
    rw [norm_mul, h1]
    rcases le_total 0 q.2 with ht | ht
    · rw [abs_of_nonneg ht, mul_comm, neg_mul]
      gcongr
      nlinarith [norm_nonneg (M q), Real.exp_pos (-(Real.pi * q.2))]
    · have h3 : Real.exp (-(Real.pi / 2 * q.2)) =
          Real.exp (-(Real.pi * q.2)) * Real.exp (Real.pi / 2 * q.2) := by
        rw [← Real.exp_add]
        ring_nf
      rw [abs_of_nonpos ht, neg_mul_neg, h3, mul_right_comm, mul_comm _ ‖M q‖]
      gcongr
      nlinarith [norm_nonneg (M q)]

end FurtherProofs.FloerNaturality
