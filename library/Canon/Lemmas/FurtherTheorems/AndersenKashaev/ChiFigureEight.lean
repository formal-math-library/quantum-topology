import Canon.Lemmas.Analysis.QuasiPeriodicLineIntegral
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Parameter

/-!
# The integrals `χ(x)` of the figure-eight knot

The integral that defines the function `χ(x)` of Andersen and Kashaev for the figure-eight knot
converges absolutely on every line in the lower half of the strip of the quantum dilogarithm and does
not depend on the line.  The function is real, and its Laplace transform is the square of the modulus
of a one-dimensional integral.  This file does not use the definition of the function.

## Main results

* `FurtherTheorems.AndersenKashaev.integral_figureEightKernel_eq`: independence of the line.
* `FurtherTheorems.AndersenKashaev.conj_integral_figureEightKernel`: the values are real.
* `FurtherTheorems.AndersenKashaev.integral_integral_figureEightKernel`: the Laplace transform.
-/

noncomputable section

open Complex MeasureTheory Filter QuantisationTheory.FiveTwo
open scoped Real Topology ComplexConjugate Convolution

namespace FurtherTheorems.AndersenKashaev

variable {b : ℂ} {ε : ℝ}

/-- The integrand of `χ(x)`. -/
def figureEightKernel (b : ℂ) (x : ℝ) (y : ℂ) : ℂ :=
  faddeevPhiC b (x - y) / faddeevPhiC b y * exp (2 * π * I * x * (2 * y - x))

/-- The integrand is holomorphic in the strip. -/
theorem differentiableAt_figureEightKernel (hb : IsParameter b) (x : ℝ) {y : ℂ}
    (hy : |y.im| < halfWidth b) : DifferentiableAt ℂ (figureEightKernel b x) y := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ => faddeevPhiC b (x - w)) y :=
    DifferentiableAt.comp (g := faddeevPhiC b) y
      (hb.differentiableAt_faddeevPhiC (by simpa using hy)) (by fun_prop)
  exact (h1.div (hb.differentiableAt_faddeevPhiC hy) (hb.faddeevPhiC_ne_zero hy)).mul
    (by fun_prop)

/-- The integrand decays exponentially in the lower half of the strip. -/
theorem exists_norm_figureEightKernel_le (hb : IsParameter b) {Y : ℝ} (hY : Y < halfWidth b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : ℝ) (y : ℂ), |y.im| ≤ Y → y.im ≤ 0 →
      ‖figureEightKernel b x y‖ ≤
        K * Real.exp (6 * π * Y * |x|) * Real.exp (2 * π * y.im * |y.re|) := by
  obtain ⟨K, hK0, hK⟩ := hb.exists_bound_faddeevPhiC hY
  refine ⟨K * K, by positivity, fun x y hy hy0 => ?_⟩
  have h1 := (hK (x - y) (by simpa using hy)).1
  have h2 := (hK y hy).2
  have e : ‖exp (2 * π * I * x * (2 * y - x))‖ = Real.exp (-(4 * π * x * y.im)) := by
    rw [norm_exp]
    congr 1
    simp [mul_re, mul_im]
    ring
  rw [figureEightKernel, div_eq_mul_inv, norm_mul, norm_mul, e]
  calc ‖faddeevPhiC b (x - y)‖ * ‖(faddeevPhiC b y)⁻¹‖ * Real.exp (-(4 * π * x * y.im))
      ≤ K * Real.exp (-(2 * π * max (x - y : ℂ).re 0 * (x - y : ℂ).im)) *
          (K * Real.exp (2 * π * max y.re 0 * y.im)) * Real.exp (-(4 * π * x * y.im)) := by
        gcongr
    _ = K * K * Real.exp (2 * π * y.im * (max (x - y.re) 0 + max y.re 0) -
          4 * π * x * y.im) := by
        rw [mul_mul_mul_comm, mul_assoc (K * K), ← Real.exp_add, ← Real.exp_add]
        simp only [sub_re, ofReal_re, sub_im, ofReal_im, zero_sub]
        ring_nf
    _ ≤ K * K * Real.exp (6 * π * Y * |x|) * Real.exp (2 * π * y.im * |y.re|) := by
        rw [mul_assoc (K * K), ← Real.exp_add]
        gcongr
        have h3 : |y.re| - |x| ≤ max (x - y.re) 0 + max y.re 0 := by
          rcases le_total y.re 0 with h | h
          · rw [abs_of_nonpos h]
            linarith [le_max_left (x - y.re) 0, le_max_right y.re 0, neg_abs_le x]
          · rw [abs_of_nonneg h]
            linarith [le_max_right (x - y.re) 0, le_max_left y.re 0, abs_nonneg x]
        have h4 : -y.im ≤ Y := (neg_le_abs _).trans hy
        have h5 : -y.im * |x| ≤ Y * |x| := mul_le_mul_of_nonneg_right h4 (abs_nonneg x)
        have h6 : -y.im * x ≤ -y.im * |x| :=
          mul_le_mul_of_nonneg_left (le_abs_self x) (by linarith)
        have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ -y.im by linarith)
        nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left (add_le_add h7 (add_le_add
          (add_le_add h6 h6) (add_le_add (add_le_add h5 h5) h5))) Real.pi_pos.le]

/-- The integral converges absolutely on every line in the lower half of the strip. -/
theorem integrable_figureEightKernel (hb : IsParameter b) (x : ℝ) (h0 : 0 < ε)
    (h1 : ε < halfWidth b) : Integrable fun t : ℝ => figureEightKernel b x (t - ε * I) := by
  obtain ⟨K, -, hK⟩ := exists_norm_figureEightKernel_le hb h1
  refine ((StateIntegral.integrable_exp_neg_mul_abs (a := 2 * π * ε) (by positivity)).const_mul
    (K * Real.exp (6 * π * ε * |x|))).mono'
    (Continuous.aestronglyMeasurable (continuous_iff_continuousAt.2 fun t => ?_))
    (.of_forall fun t => ?_)
  · exact ContinuousAt.comp (g := figureEightKernel b x)
      (differentiableAt_figureEightKernel hb x (by simp [abs_of_pos h0, h1])).continuousAt
      (by fun_prop)
  · refine (hK x _ (by simp [abs_of_pos h0]) (by simp [h0.le])).trans (le_of_eq ?_)
    simp

/-- **Independence of the line.** -/
theorem integral_figureEightKernel_eq (hb : IsParameter b) (x : ℝ) {ε' : ℝ} (h0 : 0 < ε)
    (h1 : ε < halfWidth b) (h0' : 0 < ε') (h1' : ε' < halfWidth b) :
    ∫ t : ℝ, figureEightKernel b x (t - ε * I) = ∫ t : ℝ, figureEightKernel b x (t - ε' * I) := by
  wlog hle : ε ≤ ε' generalizing ε ε'
  · exact (this h0' h1' h0 h1 (le_of_not_ge hle)).symm
  obtain ⟨K₀, hK₀, hK⟩ := exists_norm_figureEightKernel_le hb h1'
  set K := K₀ * Real.exp (6 * π * ε' * |x|) with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hi := integrable_figureEightKernel hb x h0 h1
  have hi' := integrable_figureEightKernel hb x h0' h1'
  have hline : ∀ (s t : ℝ), (t : ℂ) - s * I = t + (-s : ℝ) * I := fun s t => by
    push_cast; ring
  simp only [hline] at hi hi' ⊢
  have key := integral_sub_eq_sum_residues (F := figureEightKernel b x) (a := -ε') (b := -ε)
    (by linarith) ∅ (fun _ => 0) (by simp)
    (fun z h2 h3 _ => differentiableAt_figureEightKernel hb x
      (by rw [abs_lt]; constructor <;> linarith)) (by simp) (fun η hη => ?_) (hi'.sub hi)
  · rw [Finset.sum_empty, mul_zero] at key
    exact (sub_eq_zero.1 ((integral_sub hi' hi).symm.trans key)).symm
  · have ht : Tendsto (fun R => K * Real.exp (-(2 * π * ε * R))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (show 0 < 2 * π * ε by positivity)))).const_mul K
    obtain ⟨R, hR⟩ := eventually_atTop.1 (ht.eventually (eventually_le_nhds hη))
    refine ⟨R, fun z h2 h3 h4 => ((hK x z (by rw [abs_le]; constructor <;> linarith)
      (by linarith)).trans ?_).trans (hR _ h4)⟩
    gcongr
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (show ε ≤ -z.im by linarith) (abs_nonneg z.re)) Real.pi_pos.le]

/-- **The values are real.** -/
theorem conj_integral_figureEightKernel (hb : IsParameter b) (x : ℝ) (h0 : 0 < ε)
    (h1 : ε < halfWidth b) :
    conj (∫ t : ℝ, figureEightKernel b x (t - ε * I)) =
      ∫ t : ℝ, figureEightKernel b x (t - ε * I) := by
  rw [← integral_conj, ← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (.of_forall fun t => ?_)
  set y : ℂ := ((x - t : ℝ) : ℂ) - ε * I with hy
  have hy' : (t : ℂ) - ε * I = x - conj y := by
    simp only [hy, map_sub, map_mul, conj_ofReal, conj_I]
    push_cast
    ring
  have him : |y.im| < halfWidth b := by simpa [hy, abs_of_pos h0] using h1
  have him' : |(x - y).im| < halfWidth b := by rwa [sub_im, ofReal_im, zero_sub, abs_neg]
  change conj (figureEightKernel b x y) = figureEightKernel b x ((t : ℂ) - ε * I)
  rw [hy']
  clear_value y
  rw [figureEightKernel, figureEightKernel, map_mul, map_div₀, hb.conj_faddeevPhiC him,
    hb.conj_faddeevPhiC him', ← exp_conj, sub_sub_cancel, map_sub, conj_ofReal, div_inv_eq_mul,
    inv_mul_eq_div]
  congr 2
  simp only [map_mul, map_sub, conj_ofReal, conj_I, map_ofNat]
  ring

/-- The integrand of the integral whose square is the partition function. -/
def figureEightLaplace (b : ℂ) (μ : ℝ) (z : ℂ) : ℂ :=
  exp (2 * π * I * z ^ 2 - 2 * π * μ * z) / faddeevPhiC b z

/-- It is absolutely integrable on the lines between the heights `μ / 2` and `μ`. -/
theorem integrable_figureEightLaplace (hb : IsParameter b) {μ : ℝ} (h0 : 0 < ε)
    (h1 : ε < halfWidth b) (h2 : μ / 2 < ε) (h3 : ε < μ) :
    Integrable fun t : ℝ => figureEightLaplace b μ (t - ε * I) := by
  obtain ⟨K, hK0, hK⟩ := hb.exists_bound_faddeevPhiC h1
  set δ := min (μ - ε) (2 * ε - μ) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have him : ∀ t : ℝ, |((t : ℂ) - ε * I).im| = ε := fun t => by simp [abs_of_pos h0]
  refine ((StateIntegral.integrable_exp_neg_mul_abs (a := 2 * π * δ) (by positivity)).const_mul
    K).mono' (Continuous.aestronglyMeasurable (continuous_iff_continuousAt.2 fun t => ?_))
    (.of_forall fun t => ?_)
  · have h := hb.differentiableAt_faddeevPhiC (z := (t : ℂ) - ε * I) (by rwa [him])
    exact ContinuousAt.comp (g := figureEightLaplace b μ)
      ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => exp (2 * π * I * z ^ 2 - 2 * π * μ * z))
        ((t : ℂ) - ε * I)).div h (hb.faddeevPhiC_ne_zero (by rwa [him]))).continuousAt
      (by fun_prop)
  · have h := (hK ((t : ℂ) - ε * I) (him t).le).2
    rw [figureEightLaplace, div_eq_mul_inv, norm_mul, norm_exp]
    refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    gcongr
    have e : (2 * π * I * ((t : ℂ) - ε * I) ^ 2 - 2 * π * μ * ((t : ℂ) - ε * I)).re =
        4 * π * t * ε - 2 * π * μ * t := by
      simp [pow_two, mul_re, mul_im]
      ring
    rw [e]
    simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      sub_zero, sub_im, mul_im, add_zero, zero_sub]
    have h4 : δ ≤ μ - ε := min_le_left _ _
    have h5 : δ ≤ 2 * ε - μ := min_le_right _ _
    have h6 : 2 * t * ε - μ * t - max t 0 * ε ≤ -(δ * |t|) := by
      rcases le_total t 0 with ht | ht
      · rw [max_eq_right ht, abs_of_nonpos ht]
        nlinarith [mul_le_mul_of_nonneg_right h5 (neg_nonneg.2 ht)]
      · rw [max_eq_left ht, abs_of_nonneg ht]
        nlinarith [mul_le_mul_of_nonneg_right h4 ht]
    nlinarith [mul_le_mul_of_nonneg_left h6 Real.two_pi_pos.le]

/-- **The Laplace transform** of `χ(x)` is the square of the modulus of an integral over a line. -/
theorem integral_integral_figureEightKernel (hb : IsParameter b) {μ : ℝ} (h0 : 0 < ε)
    (h1 : ε < halfWidth b) (h2 : μ / 2 < ε) (h3 : ε < μ) :
    Integrable (fun x : ℝ => (∫ t : ℝ, figureEightKernel b x (t - ε * I)) *
        Real.exp (-(2 * π * μ * x))) ∧
      ∫ x : ℝ, (∫ t : ℝ, figureEightKernel b x (t - ε * I)) * Real.exp (-(2 * π * μ * x)) =
        ‖∫ t : ℝ, figureEightLaplace b μ (t - ε * I)‖ ^ 2 := by
  set f : ℝ → ℂ := fun t => figureEightLaplace b μ (t - ε * I) with hf
  have hi : Integrable f := integrable_figureEightLaplace hb h0 h1 h2 h3
  have hi' : Integrable fun t => conj (f t) :=
    Complex.conjLIE.toContinuousLinearEquiv.integrable_comp_iff.2 hi
  have hconv : (f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] fun t => conj (f t)) =
      fun x : ℝ => (∫ t : ℝ, figureEightKernel b x (t - ε * I)) * Real.exp (-(2 * π * μ * x)) := by
    funext x
    rw [← integral_mul_const, convolution_def]
    refine integral_congr_ae (.of_forall fun t => ?_)
    set z : ℂ := (t : ℂ) - ε * I with hz
    have hz' : ((x - t : ℝ) : ℂ) - ε * I = conj (x - z) := by
      simp only [hz, map_sub, map_mul, conj_ofReal, conj_I]
      push_cast
      ring
    have him : |(x - z).im| < halfWidth b := by simp [hz, abs_of_pos h0, h1]
    change f t * conj (f (x - t)) = figureEightKernel b x z * _
    rw [show f t = figureEightLaplace b μ z from rfl,
      show f (x - t) = figureEightLaplace b μ (((x - t : ℝ) : ℂ) - ε * I) from rfl, hz']
    clear_value z
    rw [figureEightLaplace, figureEightLaplace, figureEightKernel, map_div₀,
      hb.conj_faddeevPhiC (by rwa [conj_im, abs_neg]), conj_conj, div_inv_eq_mul, ← exp_conj,
      mul_assoc (_ / _), ofReal_exp, ← exp_add, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← mul_assoc, ← exp_add, mul_comm (faddeevPhiC b _)]
    congr 3
    simp only [map_mul, map_sub, map_pow, conj_ofReal, conj_I, map_ofNat, conj_conj]
    push_cast
    ring
  refine ⟨hconv ▸ hi.integrable_convolution _ hi', ?_⟩
  rw [← hconv, integral_convolution _ hi hi', ContinuousLinearMap.mul_apply', integral_conj,
    mul_conj, normSq_eq_norm_sq]
  push_cast
  rfl

end FurtherTheorems.AndersenKashaev

end
