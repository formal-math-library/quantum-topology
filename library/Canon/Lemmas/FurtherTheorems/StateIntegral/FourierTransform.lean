/-
The Fourier transform of Faddeev's quantum dilogarithm for complex parameters.
-/
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Fourier

/-!
# The Fourier transform of the quantum dilogarithm

For every parameter `b` with positive real part the Fourier transform of the inverse of the quantum
dilogarithm `Φ_b` along a horizontal line is again such an inverse.  The formula is known for
`b > 0` and continues holomorphically.

## Main results

* `FurtherTheorems.StateIntegral.integral_exp_div_faddeevPhiC`: the Fourier transform.
* `FurtherTheorems.StateIntegral.integrable_exp_mul_norm_faddeevPhiC_pow_iff`: the exponential factors
  that powers of the quantum dilogarithm are integrable against.
-/

noncomputable section

open Complex MeasureTheory QuantisationTheory.FiveTwo AndersenKashaev QuantumTeichmuller

open scoped Real

namespace FurtherTheorems.StateIntegral

variable {b z : ℂ} {a c : ℝ}

/-- The inversion formula on the strip. -/
theorem faddeevPhiC_mul_neg_of_abs_im_lt (hb : 0 < b.re) (hz : |z.im| < width b / 2) :
    faddeevPhiC b z * faddeevPhiC b (-z) =
      exp (π * I * z ^ 2 + π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12) := by
  obtain ⟨d0, hd⟩ := isHeight_default hb
  rw [faddeevPhiC_eq_exp_faddeevPhiLog hb hz,
    faddeevPhiC_eq_exp_faddeevPhiLog hb (by simpa using hz), ← exp_add,
    ← logPhi_sub_neg hb hd d0 hz, sub_eq_add_neg]
  congr 2
  rw [faddeevPhiLog_eq_logPhi, logPhi, logPhi, ← integral_neg, ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [kernel]
  rw [show ((-t : ℝ) : ℂ) + ((b.re⁻¹ + b⁻¹.re⁻¹)⁻¹ : ℝ) * I =
    -(t + (-(b.re⁻¹ + b⁻¹.re⁻¹)⁻¹ : ℝ) * I) by push_cast; ring, mul_neg b, neg_div, sinh_neg,
    sinh_neg]
  simp only [mul_neg, neg_mul, neg_neg, div_neg]

/-- Holomorphic functions on the right half plane that agree at the positive numbers are equal. -/
theorem eq_of_forall_ofReal {f g : ℂ → ℂ} (hf : ∀ z, 0 < z.re → DifferentiableAt ℂ f z)
    (hg : ∀ z, 0 < z.re → DifferentiableAt ℂ g z) (h : ∀ r : ℝ, 0 < r → f r = g r)
    (hb : 0 < b.re) : f b = g b := by
  have han {f : ℂ → ℂ} (hf : ∀ z, 0 < z.re → DifferentiableAt ℂ f z) :
      AnalyticOnNhd ℂ f {z | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hf z hz).differentiableWithinAt)
      (isOpen_lt continuous_const continuous_re)
  refine (han hf).eqOn_of_preconnected_of_frequently_eq (han hg)
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1) (by simp) ?_ hb
  refine (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩ : Filter.Tendsto (fun r : ℝ => ((1 + r : ℝ) : ℂ))
    (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 {1}ᶜ)).frequently ?_
  · exact ((by fun_prop : Continuous fun r : ℝ => ((1 + r : ℝ) : ℂ)).tendsto' 0 1
      (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    simpa using (ne_of_gt (show (0 : ℝ) < r from hr))
  · refine (eventually_mem_nhdsWithin.mono fun r hr => ?_).frequently
    exact h _ (add_pos one_pos hr)

/-- The Fourier transform of a weight for every parameter with positive real part. -/
theorem integral_holWeight (hb : 0 < b.re) (ha : 0 < a) (hc : 0 < c) (hac : a + c < 1) (ν : ℝ) :
    ∫ s : ℝ, holWeight b 1 a c s (-ν) = fourierValue b a c ν := by
  have ha1 : a < 1 := by linarith
  have hc1 : c < 1 := by linarith
  have hreal (r : ℝ) (hr : 0 < r) :
      ∫ s : ℝ, holWeight r 1 a c s (-ν) = fourierValue r a c ν := by
    have hp := isParameter_ofReal hr
    simp only [holWeight_eq hp ha ha1, integral_const_mul,
      integral_exp_mul_exp_div_dilogAt hp ha hc hac, fourierValue_eq hp hc hc1]
  refine eq_of_forall_ofReal (f := fun z => ∫ s : ℝ, holWeight z 1 a c s (-ν))
    (g := fun z => fourierValue z a c ν) (fun z hz => ?_) (fun z hz => ?_) hreal hb
  · have h := differentiableAt_integral_prod_holWeight (fun _ : Unit => (1 : ℤˣ))
      (a₁ := fun _ => a) (a₃ := fun _ => c) (fun _ => 0) (fun _ => 1) (fun _ _ => -ν)
      (fun _ => continuous_const) (fun _ => ha) (fun _ => hc.le) (fun _ => hac.le) ?_ hz
    · simpa using h
    · have h1 := hreal 1 one_pos
      simp only [ofReal_one] at h1
      simp only [Finset.univ_unique, Finset.prod_singleton, zero_add, mul_one, h1, fourierValue]
      exact div_ne_zero (exp_ne_zero _) (exp_ne_zero _)
  · have hne : z ≠ 0 := AndersenKashaev.ne_zero_of_re_pos hz
    unfold fourierValue
    refine DifferentiableAt.div (by fun_prop (disch := exact hne)) ?_ (exp_ne_zero _)
    refine (AndersenKashaev.differentiableAt_faddeevPhiLog hz
      (ζ := fun z : ℂ => ν + (c - 1) * ((z + z⁻¹) / 2) * I) (fun w hw => ?_) ?_).cexp
    · have := AndersenKashaev.ne_zero_of_re_pos hw
      fun_prop (disch := assumption)
    · have hw := AndersenKashaev.width_pos hz
      simp only [AndersenKashaev.width] at hw ⊢
      simp [abs_mul, -inv_re, -inv_im]
      rw [abs_of_neg (by linarith : c - 1 < 0), abs_of_pos (half_pos hw)]
      nlinarith

/-- The real part of half of `b + b⁻¹` is half of the width of the strip. -/
theorem re_half (b : ℂ) : ((b + b⁻¹) / 2).re = width b / 2 := by
  simp [width, -inv_re]

/-- **The Fourier transform** of the inverse of the quantum dilogarithm, for every parameter with
positive real part. -/
theorem integral_exp_div_faddeevPhiC (hb : 0 < b.re) {M e : ℂ} (hM : 0 < M.im)
    (hMe : M.im + e.im < 0) (he : -(width b / 2) < e.im) :
    ∫ s : ℝ, exp (-(2 * π * I * M * (s + e))) / faddeevPhiC b (s + e) =
      exp (π * I * M ^ 2 - π * I * ((b + b⁻¹) ^ 2 + 1) / 12) /
        faddeevPhiC b (M - I * ((b + b⁻¹) / 2)) := by
  have hre := re_half b
  set H := (b + b⁻¹) / 2 with hH
  have hb2 : b + b⁻¹ = 2 * H := by rw [hH]; ring
  have h0 : 0 < H.re := hre ▸ half_pos (width_pos hb)
  rw [← hre] at he
  obtain ⟨c, hc⟩ : ∃ c : ℝ, M.im = H.re * c := ⟨M.im / H.re, by field_simp⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, e.im = H.re * (a - 1) := ⟨1 + e.im / H.re, by field_simp; ring⟩
  obtain ⟨ν, rfl⟩ : ∃ ν : ℝ, M = ν + I * H * c :=
    ⟨M.re + H.im * c, Complex.ext (by simp) (by simp [hc])⟩
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, e = r + I * H * (a - 1 : ℝ) :=
    ⟨e.re + H.im * (a - 1), Complex.ext (by simp [-ofReal_sub]) (by simp [-ofReal_sub, ha])⟩
  rw [hc] at hM hMe
  rw [ha] at hMe he
  have hc0 : 0 < c := pos_of_mul_pos_right hM h0.le
  have ha0 : 0 < a := by nlinarith
  have hac : a + c < 1 := by nlinarith
  have hz (s : ℝ) : |((s : ℂ) + I * H * (a - 1 : ℝ)).im| < width b / 2 := by
    rw [← hre, abs_lt]
    constructor <;> simp [-ofReal_sub] <;> nlinarith
  have hz' : |((ν : ℂ) + I * H * c - I * H).im| < width b / 2 := by
    rw [← hre, abs_lt]
    constructor <;> simp <;> nlinarith
  have key (s : ℝ) : exp (-(2 * π * I * (ν + I * H * c) * (s + (r + I * H * (a - 1 : ℝ))))) /
      faddeevPhiC b (s + (r + I * H * (a - 1 : ℝ))) =
        exp (-(2 * π * I * (ν + I * H * c) * (I * H * (a - 1 : ℝ))) -
          π / 4 * ((a * c + (a - c) / 3) * (b + b⁻¹) ^ 2 - (2 + (b + b⁻¹) ^ 2) / 6) * I) *
            holWeight b 1 a c (s + r) (-ν) := by
    have e : ((s + r : ℝ) : ℂ) - ((1 : ℤˣ) : ℤ) * (1 - a) * ((b + b⁻¹) / 2) * I =
        (s + r : ℝ) + I * H * (a - 1 : ℝ) := by
      push_cast
      simp only [one_mul]
      ring
    rw [← add_assoc, ← ofReal_add, faddeevPhiC_eq_exp_faddeevPhiLog hb (hz _), ← exp_sub, holWeight,
      holExponent, e, ← exp_add, hb2]
    congr 1
    push_cast
    simp only [one_mul]
    linear_combination -(2 * π * H * c * (s + r)) * I_sq
  simp only [key, integral_const_mul]
  rw [integral_add_right_eq_self (fun s => holWeight b 1 a c s (-ν)),
    integral_holWeight hb ha0 hc0 hac, fourierValue, faddeevPhiC_eq_exp_faddeevPhiLog hb hz',
    mul_div_assoc', ← exp_add]
  congr 2
  · rw [hb2]
    push_cast
    ring_nf
    simp only [show I ^ 3 = -I by rw [pow_succ, I_sq]; ring, I_sq]
    ring
  · congr 1
    ring

/-- The quantum dilogarithm is continuous on the horizontal lines of the strip. -/
theorem continuous_faddeevPhiC_add (hb : 0 < b.re) {w : ℂ} (hw : |w.im| < width b / 2) :
    Continuous fun s : ℝ => faddeevPhiC b (s + w) := by
  obtain ⟨-, hd⟩ := isHeight_default hb
  have h (s : ℝ) : |((s : ℂ) + w).im| < width b / 2 := by simpa using hw
  simp only [faddeevPhiC_eq_exp_faddeevPhiLog hb (h _), faddeevPhiLog_eq_logPhi]
  exact continuous_iff_continuousAt.2 fun s => ((hasDerivAt_logPhi hb hd (h s)).continuousAt.comp
    (f := fun s : ℝ => (s : ℂ) + w) (by fun_prop)).cexp

/-- On a horizontal line in the strip a power of the quantum dilogarithm is integrable against
`exp (2 π κ s)` exactly for the exponents `κ` between those at its two ends. -/
theorem integrable_exp_mul_norm_faddeevPhiC_pow_iff (hb : 0 < b.re) {κ : ℝ} {w : ℂ}
    (hw : |w.im| < width b / 2) (n : ℕ) :
    (Integrable fun s : ℝ => Real.exp (2 * π * κ * s) * ‖faddeevPhiC b (s + w)‖ ^ n) ↔
      κ ∈ Set.Ioo 0 (n * w.im) := by
  obtain ⟨d0, hd⟩ := isHeight_default hb
  obtain ⟨C, hC⟩ := exists_abs_re_logPhi_add_le hb hd d0 hw
  set v := n * w.im with hv
  have hC (s : ℝ) : Real.exp (2 * π * (κ * s - max (s + w.re) 0 * v) - n * C) ≤
      ‖Real.exp (2 * π * κ * s) * ‖faddeevPhiC b (s + w)‖ ^ n‖ ∧
        ‖Real.exp (2 * π * κ * s) * ‖faddeevPhiC b (s + w)‖ ^ n‖ ≤
          Real.exp (2 * π * (κ * s - max (s + w.re) 0 * v) + n * C) := by
    have hz : ((s : ℂ) + w).im = w.im := by simp
    have h1 := abs_le.1 (hC (s + w) (by rw [hz]))
    rw [faddeevPhiC_eq_exp_faddeevPhiLog hb (by rwa [hz]), norm_mul, Real.norm_eq_abs, Real.abs_exp,
      norm_pow, norm_norm, norm_exp, ← Real.exp_nat_mul, ← Real.exp_add, faddeevPhiLog_eq_logPhi]
    simp only [add_re, ofReal_re, hz] at h1
    have h2 := mul_le_mul_of_nonneg_left h1.1 n.cast_nonneg
    have h3 := mul_le_mul_of_nonneg_left h1.2 n.cast_nonneg
    rw [hv]
    exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩
  constructor
  · intro h
    have key {S : Set ℝ} (hS : volume S = ⊤) {c : ℝ}
        (hc : ∀ s ∈ S, c ≤ 2 * π * (κ * s - max (s + w.re) 0 * v) - n * C) : False := by
      have := h.measure_norm_ge_lt_top (Real.exp_pos c)
      refine (measure_mono fun s hs => ?_).not_gt (hS ▸ this)
      exact (Real.exp_le_exp.2 (hc s hs)).trans (hC s).1
    constructor
    · by_contra! h0
      refine key (S := Set.Iic (min 0 (-w.re))) Real.volume_Iic (c := -(n * C)) fun s hs => ?_
      obtain ⟨h1, h2⟩ := le_min_iff.1 (Set.mem_Iic.1 hs)
      rw [max_eq_right (by linarith)]
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h0 h1, Real.pi_pos]
    · by_contra! h0
      refine key (S := Set.Ici (max 0 (-w.re))) Real.volume_Ici (c := -(2 * π * w.re * v) - n * C)
        fun s hs => ?_
      obtain ⟨h1, h2⟩ := max_le_iff.1 (Set.mem_Ici.1 hs)
      rw [max_eq_left (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.2 h0) h1, Real.pi_pos]
  · rintro ⟨h0, h1⟩
    have hε : 0 < min κ (v - κ) := lt_min h0 (sub_pos.2 h1)
    refine ((StateIntegral.integrable_exp_neg_mul_abs
      (mul_pos Real.two_pi_pos hε)).const_mul (Real.exp (n * C + 2 * π * (|w.re| * v)))).mono'
        (Continuous.aestronglyMeasurable ?_) (.of_forall fun s => (hC s).2.trans ?_)
    · have := continuous_faddeevPhiC_add hb hw
      fun_prop
    · have h2 : κ * s - max (s + w.re) 0 * v ≤ |w.re| * v - min κ (v - κ) * |s| := by
        have h3 := neg_abs_le w.re
        rcases le_total 0 s with h | h
        · rw [abs_of_nonneg h]
          nlinarith [le_max_left (s + w.re) 0, min_le_right κ (v - κ)]
        · rw [abs_of_nonpos h]
          nlinarith [le_max_right (s + w.re) 0, min_le_left κ (v - κ), abs_nonneg w.re]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [Real.pi_pos]

end FurtherTheorems.StateIntegral

end
