/-
A weight whose tail function is no filter at a gap.
-/
import Canon.Quantum.Lattice.KuboHall
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# An admissible weight without a filter

An admissible weight need not have moments: the tail function of the Fejér weight is not
integrable, so it is no filter.

* `Quantum.Lattice.exists_isWeight_not_integrable_filter`
-/

open MeasureTheory Filter Asymptotics Set Real
open scoped FourierTransform Topology

namespace Quantum.Lattice

open Quantum.SpectralFlow (IsWeight filter)

variable {γ : ℝ} {w : ℝ → ℝ}

/-- The Fourier transform at a frequency as an exponential integral. -/
theorem fourier_eq_integral_exp (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = ∫ t, f t * Complex.exp (-(Complex.I * ((2 * π * ξ : ℝ) : ℂ) * t)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast
  ring

open scoped ContDiff in
/-! ### A weight without moments -/

/-- The tent of width one. -/
theorem integral_tent_mul_exp {c : ℝ} (hc : c ≠ 0) :
    ∫ ξ : ℝ, ((max (1 - |ξ|) 0 : ℝ) : ℂ) * Complex.exp (Complex.I * c * ξ) =
      ((2 * (1 - cos c) / c ^ 2 : ℝ) : ℂ) := by
  have hsupp : ∀ ξ : ℝ, ξ ∉ Ioc (-1 : ℝ) 1 →
      ((max (1 - |ξ|) 0 : ℝ) : ℂ) * Complex.exp (Complex.I * c * ξ) = 0 := fun ξ hξ => by
    have : 1 ≤ |ξ| := by
      by_contra h
      rw [not_le, abs_lt] at h
      exact hξ ⟨h.1, h.2.le⟩
    simp [max_eq_right (sub_nonpos.2 this)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hI : Complex.I * (c : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hc'
  have hd : ∀ (s : ℂ) (x : ℝ), HasDerivAt
      (fun ξ : ℝ => ((1 + s * ξ) / (Complex.I * c) - s / (Complex.I * c) ^ 2) *
        Complex.exp (Complex.I * c * ξ))
      ((1 + s * x) * Complex.exp (Complex.I * c * x)) x := fun s x => by
    refine HasDerivAt.congr_deriv
      (((((hasDerivAt_id x).ofReal_comp.const_mul s).const_add 1).div_const
        (Complex.I * c)).sub_const (s / (Complex.I * c) ^ 2) |>.mul
      (((hasDerivAt_id x).ofReal_comp.const_mul (Complex.I * c)).cexp)) ?_
    simp only [id, Complex.ofReal_one, mul_one]
    field_simp
    ring
  rw [intervalIntegral.integral_congr (g := fun ξ => (1 + 1 * (ξ : ℂ)) *
      Complex.exp (Complex.I * c * ξ)) fun ξ hξ => by
        rw [uIcc_of_le (by norm_num)] at hξ
        simp [abs_of_nonpos hξ.2, max_eq_left (show (0 : ℝ) ≤ 1 + ξ by linarith [hξ.1])],
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd 1 x)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_congr (g := fun ξ => (1 + (-1) * (ξ : ℂ)) *
      Complex.exp (Complex.I * c * ξ)) fun ξ hξ => by
        rw [uIcc_of_le (by norm_num)] at hξ
        simp [abs_of_nonneg hξ.1, max_eq_left (sub_nonneg.2 hξ.2), ← sub_eq_add_neg],
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd (-1) x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  push_cast
  rw [Complex.cos]
  simp only [mul_zero, Complex.exp_zero, mul_one, mul_neg, neg_mul]
  rw [mul_comm Complex.I (c : ℂ)]
  field_simp
  simp only [Complex.I_sq]
  ring

/-- An admissible weight whose tail function is not integrable: the Fejér weight, of transform
the tent on the band. It is therefore no filter. -/
theorem exists_isWeight_not_integrable_filter (hγ : 0 < γ) :
    ∃ w : ℝ → ℝ, IsWeight γ w ∧ ¬ Integrable (filter w) ∧ ¬ IsGapFilter γ (filter w) := by
  set T : ℝ → ℂ := fun ξ => ((max (1 - |ξ|) 0 : ℝ) : ℂ) with hT
  set k : ℝ → ℝ := fun t => if t = 0 then 1 else (1 - cos (2 * π * t)) / (2 * π ^ 2 * t ^ 2)
    with hk
  have hTc : Continuous T := by fun_prop
  have hTs : HasCompactSupport T := .intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun ξ hξ => by
    have : 1 ≤ |ξ| := (not_le.1 fun h => hξ (abs_le.1 h)).le
    simp [hT, max_eq_right (sub_nonpos.2 this)]
  have hTint : Integrable T := hTc.integrable_of_hasCompactSupport hTs
  have hinv : 𝓕⁻ T =ᵐ[volume] fun t => (k t : ℂ) := by
    refine (Measure.ae_ne volume 0).mono fun t ht => ?_
    rw [Real.fourierInv_eq']
    have hc : 2 * π * t ≠ 0 := mul_ne_zero two_pi_pos.ne' ht
    rw [show (fun v : ℝ => Complex.exp ((↑(2 * π * inner ℝ v t) : ℂ) * Complex.I) • T v) =
        fun ξ : ℝ => ((max (1 - |ξ|) 0 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((2 * π * t : ℝ) : ℂ) * ξ) from funext fun v => by
      simp only [hT, smul_eq_mul]
      rw [mul_comm]
      congr 2
      simp
      ring, integral_tent_mul_exp hc]
    simp only [hk, if_neg ht]
    congr 1
    field_simp
  have hk0 : ∀ t, 0 ≤ k t := fun t => by
    simp only [hk]
    split_ifs with h
    · norm_num
    · exact div_nonneg (sub_nonneg.2 (cos_le_one _)) (by positivity)
  have hkb : ∀ t, k t ≤ 2 * (1 + t ^ 2)⁻¹ := fun t => by
    simp only [hk]
    split_ifs with h
    · simp [h]
    · rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 1 - cos (2 * π * t) ≤ 2 := by linarith [neg_one_le_cos (2 * π * t)]
      have h2 : 1 - cos (2 * π * t) ≤ (2 * π * t) ^ 2 / 2 := by
        linarith [one_sub_sq_div_two_le_cos (x := 2 * π * t)]
      have h3 : (4 : ℝ) ≤ 4 * π ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg t),
        mul_le_mul_of_nonneg_right h3 (sq_nonneg t)]
  have hkint : Integrable k := by
    refine (integrable_inv_one_add_sq.const_mul 2).mono' ?_ (.of_forall fun t => ?_)
    · exact (Measurable.ite (measurableSet_singleton 0) measurable_const
        (by fun_prop)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (hk0 t)]
      exact hkb t
  have hfour : 𝓕 (fun t => (k t : ℂ)) = T := by
    have h := hTc.fourier_fourierInv_eq hTint ?_
    · refine Eq.trans (funext fun ξ => ?_) h
      exact integral_congr_ae (hinv.mono fun t ht => by simp only [ht])
    · have h' : 𝓕⁻ T =ᵐ[volume] fun t => (k t : ℂ) := hinv
      rw [show (𝓕 T) = fun t => (𝓕⁻ T) (-t) from funext fun t => by
        rw [Real.fourierInv_eq_fourier_neg, neg_neg]]
      exact (hkint.ofReal.congr h'.symm).comp_neg
  -- the scaled weight
  set a : ℝ := γ / (2 * π) with ha
  have ha0 : 0 < a := by positivity
  set w : ℝ → ℝ := fun t => a * k (a * t) with hw
  have hwint : Integrable w := (hkint.comp_mul_left' ha0.ne').const_mul a
  have hweight : IsWeight γ w := by
    have hhat : ∀ ω : ℝ, ∫ t, (w t : ℂ) * Complex.exp (-(Complex.I * ω * t)) = T (ω / γ) := by
      intro ω
      rw [← congrFun hfour (ω / γ), fourier_eq_integral_exp]
      calc _ = ∫ t, (a : ℂ) * ((k (a * t) : ℂ) *
            Complex.exp (-(Complex.I * ((2 * π * (ω / γ) : ℝ) : ℂ) * ((a * t : ℝ) : ℂ)))) :=
          integral_congr_ae (.of_forall fun t => by
            simp only [hw, Complex.ofReal_mul, mul_assoc]
            congr 3
            simp only [ha]
            push_cast
            field_simp [Real.pi_ne_zero, hγ.ne'])
        _ = _ := by
          rw [integral_const_mul, Measure.integral_comp_mul_left
            (fun s : ℝ => (k s : ℂ) *
              Complex.exp (-(Complex.I * ((2 * π * (ω / γ) : ℝ) : ℂ) * (s : ℂ)))) a,
            abs_of_pos (inv_pos.2 ha0), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
            mul_inv_cancel₀ ha0.ne', Complex.ofReal_one, one_mul]
    refine ⟨hwint, ?_, fun ω hω => ?_⟩
    · have h0 := hhat 0
      simp only [hT, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one,
        zero_div, abs_zero, sub_zero, max_eq_left zero_le_one, integral_complex_ofReal] at h0
      exact_mod_cast h0
    · rw [hhat]
      have : 1 ≤ |ω / γ| := by rwa [abs_div, abs_of_pos hγ, le_div_iff₀ hγ, one_mul]
      simp [hT, max_eq_right (sub_nonpos.2 this)]
  -- its tail dominates a multiple of the inverse
  have hlow : ∀ t : ℝ, 4 / γ < t → (16 * π * γ)⁻¹ * t⁻¹ ≤ filter w t * 1 := by
    intro t ht
    have ht0 : 0 < t := (by positivity : (0 : ℝ) < 4 / γ).trans ht
    rw [mul_one, SpectralFlow.filter, if_pos ht0.le]
    have hw0 : ∀ u, 0 ≤ w u := fun u => mul_nonneg ha0.le (hk0 _)
    calc (16 * π * γ)⁻¹ * t⁻¹ ≤ ∫ u in t..(2 * t), (1 - cos (γ * u)) / (π * γ * (4 * t ^ 2)) := by
          rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
              (Continuous.intervalIntegrable (by fun_prop) _ _)
              (Continuous.intervalIntegrable (by fun_prop) _ _),
            intervalIntegral.integral_const, intervalIntegral.integral_comp_mul_left _ hγ.ne',
            integral_cos, smul_eq_mul, smul_eq_mul, ← mul_inv,
            le_div_iff₀ (by positivity)]
          have h0 : sin (γ * (2 * t)) - sin (γ * t) ≤ 2 := by
            linarith [sin_le_one (γ * (2 * t)), neg_one_le_sin (γ * t)]
          have h1 := mul_le_mul_of_nonneg_left h0 (inv_nonneg.2 hγ.le)
          have h2 : (16 * π * γ * t)⁻¹ * (π * γ * (4 * t ^ 2)) = t / 4 := by
            field_simp; ring
          have h3 : γ⁻¹ * 2 = 4 / γ / 2 := by ring
          rw [h2]
          linarith
      _ ≤ ∫ u in t..(2 * t), w u := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (Continuous.intervalIntegrable (by fun_prop) _ _) hwint.intervalIntegrable
            fun u hu => ?_
          have hu0 : 0 < u := ht0.trans_le hu.1
          have heq : w u = (1 - cos (γ * u)) / (π * γ * u ^ 2) := by
            simp only [hw, hk, if_neg (mul_pos ha0 hu0).ne']
            rw [show 2 * π * (a * u) = γ * u by simp only [ha]; field_simp]
            simp only [ha]
            field_simp
          rw [heq]
          refine div_le_div_of_nonneg_left (sub_nonneg.2 (cos_le_one _)) (by positivity) ?_
          gcongr
          nlinarith [hu.2]
      _ ≤ _ := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          exact setIntegral_mono_set hwint.integrableOn (.of_forall hw0)
            Ioc_subset_Ioi_self.eventuallyLE
  have hnot : ¬ Integrable (filter w) := fun h => by
    refine not_integrableOn_Ioi_inv (a := 4 / γ) ?_
    refine (h.norm.const_mul (16 * π * γ)).integrableOn.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := (by positivity : (0 : ℝ) < 4 / γ).trans ht
    have := hlow t ht
    rw [mul_one, inv_mul_le_iff₀ (by positivity)] at this
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht0)]
    exact this.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  exact ⟨w, hweight, hnot, fun h => hnot h.integrable⟩

end Quantum.Lattice
