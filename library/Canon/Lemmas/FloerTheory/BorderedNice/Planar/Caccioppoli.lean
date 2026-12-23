/-
The integral of the derivative of an almost holomorphic map of the disc to the strip.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.Planar
import Canon.Lemmas.FloerAnalysis.NICE.CauchyTransform
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The derivative has a uniformly bounded integral

Let a map of the disc to the strip be almost holomorphic, its real part having the limits of a
fixed function `P₀` at all but finitely many points `S` of the circle, and let the differential of
`P₀` grow at most like the inverse distance to `S`.  Against the square of the weight
`w = √∏ ‖z - c‖` the energy is bounded in terms of `P₀` alone: a cut-off of `(Re F - P₀) w`, times
`w`, has compact support.  The zero set of `Re F - P₀` is covered by the same bound for
`P₀ + 1 - ‖z‖²`.  As the inverse square of the weight is integrable, so is the derivative.

## Main results

* `FloerTheory.BorderedNice.lintegral_weight_mul_energy_le`: the weighted bound.
* `FloerTheory.BorderedNice.exists_integral_norm_fderiv_le`: the bound of the integral.
-/

open Set MeasureTheory Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace FloerTheory.BorderedNice

/-- A map with complex linear differential for a structure near the standard one is almost
complex linear. -/
theorem norm_apply_I_sub_le {A T : ℂ →L[ℝ] ℂ} (hT : ∀ a, ‖T a - Complex.I * a‖ ≤ 1 / 8 * ‖a‖)
    (hA : ∀ a, A (T a) = Complex.I * A a) :
    ‖A Complex.I - Complex.I * A 1‖ ≤ 1 / 4 * ‖A 1‖ := by
  set d := Complex.I - T 1
  have hd : ‖d‖ ≤ 1 / 8 := by
    have := hT 1
    rw [mul_one, norm_sub_rev, norm_one, mul_one] at this
    exact this
  have h1 : A Complex.I - Complex.I * A 1 = A d := by simp [d, hA]
  have h2 : A d = d.re • A 1 + d.im • A Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have hI : ‖A Complex.I‖ ≤ ‖A 1‖ + ‖A d‖ := by
    calc ‖A Complex.I‖ = ‖Complex.I * A 1 + A d‖ := by rw [← h1, add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans_eq (by rw [norm_mul, Complex.norm_I, one_mul])
  have hri : |d.re| + |d.im| ≤ 3 / 16 := by
    have h5 := Complex.sq_norm d
    rw [Complex.normSq_apply] at h5
    nlinarith [abs_mul_abs_self d.re, abs_mul_abs_self d.im, sq_nonneg (|d.re| - |d.im|),
      norm_nonneg d, abs_nonneg d.re, abs_nonneg d.im]
  have h3 : ‖A d‖ ≤ 3 / 16 * ‖A 1‖ + 1 / 8 * ‖A d‖ := by
    calc ‖A d‖ ≤ |d.re| * ‖A 1‖ + |d.im| * ‖A Complex.I‖ := by
          rw [h2]
          exact (norm_add_le _ _).trans_eq (by simp)
      _ ≤ |d.re| * ‖A 1‖ + |d.im| * (‖A 1‖ + ‖A d‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hI (abs_nonneg _))
      _ = (|d.re| + |d.im|) * ‖A 1‖ + |d.im| * ‖A d‖ := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hri (norm_nonneg _))
          (mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm d).trans hd) (norm_nonneg _))
  rw [h1]
  have h4 := norm_nonneg (A 1)
  linarith [h3]

/-- The cut-off is at most the argument times its derivative. -/
theorem softRamp_le_mul_deriv {ε t : ℝ} (hε : 0 < ε) :
    softRamp ε t ≤ t * softRampDeriv ε t := by
  rcases le_or_gt t ε with h | h
  · rw [softRamp_eq_zero h, softRampDeriv_eq_zero hε h, mul_zero]
  have htp : 0 < t := hε.trans h
  have he : softRamp ε t = t * softRampDeriv ε t - 2 * ε * (t - ε) / t := by
    simp only [softRamp, softRampDeriv, max_eq_left h.le]
    field_simp
    ring
  have : 0 ≤ 2 * ε * (t - ε) / t := div_nonneg (mul_nonneg (by positivity) (by linarith)) htp.le
  linarith

/-- The inverse of a product of distances is bounded by the sum of the inverses. -/
theorem exists_prod_inv_le (S : Finset ℂ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∉ S,
    ∏ c ∈ S, ‖z - c‖⁻¹ ≤ K * (1 + ∑ c ∈ S, ‖z - c‖⁻¹) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_le_one, by simp⟩
  | @insert d S hd ih =>
    obtain ⟨K, hK, h⟩ := ih
    refine ⟨K * (1 + ∑ c ∈ S, ‖d - c‖⁻¹), by positivity, fun z hz => ?_⟩
    obtain ⟨hzd, hzS⟩ : z ≠ d ∧ z ∉ S := by simpa [not_or] using hz
    rw [Finset.prod_insert hd, Finset.sum_insert hd]
    set b := ‖z - d‖
    have hb : 0 < b := norm_pos_iff.2 (sub_ne_zero.2 hzd)
    have hpair : ∀ c ∈ S, b⁻¹ * ‖z - c‖⁻¹ ≤ ‖d - c‖⁻¹ * (b⁻¹ + ‖z - c‖⁻¹) := fun c hc => by
      have hc' : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => hzS (e ▸ hc))
      have hdc : 0 < ‖d - c‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => hd (e ▸ hc))
      have hle : ‖d - c‖ ≤ b + ‖z - c‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub d z c
        rwa [norm_sub_rev d z] at this
      rw [inv_add_inv hb.ne' hc'.ne', ← mul_inv, inv_mul_eq_div, div_div, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hb hc']
    have hsum : b⁻¹ * ∑ c ∈ S, ‖z - c‖⁻¹ ≤
        (∑ c ∈ S, ‖d - c‖⁻¹) * (b⁻¹ + ∑ c ∈ S, ‖z - c‖⁻¹) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun c hc => (hpair c hc).trans ?_
      gcongr
      exact Finset.single_le_sum (f := fun c => ‖z - c‖⁻¹) (fun i _ => by positivity) hc
    have hnn : 0 ≤ ∑ c ∈ S, ‖z - c‖⁻¹ := Finset.sum_nonneg fun c _ => by positivity
    have hdn : 0 ≤ ∑ c ∈ S, ‖d - c‖⁻¹ := Finset.sum_nonneg fun c _ => by positivity
    calc b⁻¹ * ∏ c ∈ S, ‖z - c‖⁻¹ ≤ b⁻¹ * (K * (1 + ∑ c ∈ S, ‖z - c‖⁻¹)) :=
          mul_le_mul_of_nonneg_left (h z hzS) (by positivity)
      _ = K * (b⁻¹ + b⁻¹ * ∑ c ∈ S, ‖z - c‖⁻¹) := by ring
      _ ≤ K * (b⁻¹ + (∑ c ∈ S, ‖d - c‖⁻¹) * (b⁻¹ + ∑ c ∈ S, ‖z - c‖⁻¹)) := by gcongr
      _ ≤ _ := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hK
        nlinarith [inv_nonneg.2 hb.le]

/-- The inverse distance to a point is integrable on the disc. -/
theorem integrableOn_norm_sub_inv (c : ℂ) :
    IntegrableOn (fun z : ℂ => ‖z - c‖⁻¹) (ball 0 1) := by
  have h0 : IntegrableOn (fun u : ℂ => ‖u⁻¹‖) (ball (-c) 1) :=
    ((FloerAnalysis.locallyIntegrable_inv.integrableOn_isCompact
      (isCompact_closedBall (-c) 1)).mono_set ball_subset_closedBall).norm
  have h : IntegrableOn (fun u : ℂ => ‖u‖⁻¹) (ball (-c) 1) :=
    h0.congr_fun (fun u _ => norm_inv u) measurableSet_ball
  rw [← (measurePreserving_sub_right volume c).integrableOn_comp_preimage
    (MeasurableEquiv.subRight c).measurableEmbedding] at h
  have he : (fun z : ℂ => z - c) ⁻¹' ball (-c) 1 = ball 0 1 := by
    ext z
    simp [mem_ball, dist_eq_norm]
  rwa [he] at h

/-- **The weighted bound.**  Off the zeros of `Re F - P` the energy against the square of a weight
that vanishes where the boundary values are unknown is bounded by the differentials of `P` and of
the weight. -/
theorem lintegral_weight_mul_energy_le {F : ℂ → ℂ} {P w : ℂ → ℝ} {S : Set ℂ}
    (hF : ContDiffOn ℝ 2 F (ball 0 1))
    (hA : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ F z Complex.I - Complex.I * fderiv ℝ F z 1‖ ≤
      1 / 4 * ‖fderiv ℝ F z 1‖)
    (hP : ContDiffOn ℝ 1 P (ball 0 1)) (hPb : ∀ z ∈ ball (0 : ℂ) 1, |(F z).re - P z| ≤ 2)
    (hlim : ∀ c : ℂ, ‖c‖ = 1 → c ∉ S →
      Tendsto (fun z => (F z).re - P z) (𝓝[ball 0 1] c) (𝓝 0))
    (hw : ContDiffOn ℝ 1 w (ball 0 1)) (hwc : Continuous w) (hw0 : ∀ z, 0 ≤ w z)
    (hwS : ∀ c ∈ S, w c = 0)
    (hG : IntegrableOn (fun z => (w z * ‖fderiv ℝ P z‖ + ‖fderiv ℝ w z‖) ^ 2) (ball 0 1)) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal ({z | (F z).re ≠ P z ∧ 0 < w z}.indicator
        (fun z => w z ^ 2 * ‖fderiv ℝ F z 1‖ ^ 2) z) ≤
      ENNReal.ofReal
        (1024 * ∫ z in ball (0 : ℂ) 1, (w z * ‖fderiv ℝ P z‖ + ‖fderiv ℝ w z‖) ^ 2) := by
  classical
  set Ω : Set ℂ := ball 0 1
  have hΩ : IsOpen Ω := isOpen_ball
  have hFd : ∀ z ∈ Ω, DifferentiableAt ℝ F z := fun z hz =>
    (hF.contDiffAt (hΩ.mem_nhds hz)).differentiableAt two_ne_zero
  set v : ℂ → ℝ := fun z => (F z).im
  set φ : ℂ → ℝ := fun z => ((F z).re - P z) * w z
  have hre : ContDiffOn ℝ 1 (fun z => (F z).re) Ω :=
    Complex.reCLM.contDiff.comp_contDiffOn (hF.of_le one_le_two)
  have him : ContDiffOn ℝ 2 v Ω := Complex.imCLM.contDiff.comp_contDiffOn hF
  have hφ : ContDiffOn ℝ 1 φ Ω := (hre.sub hP).mul hw
  -- the extension of `φ` by zero is continuous on the closed disc
  set φ₀ : ℂ → ℝ := fun z => if z ∈ Ω then φ z else 0
  have hφ₀ : ContinuousOn φ₀ (closedBall 0 1) := by
    intro z hz
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hz1 | hz1
    · have hm : Ω ∈ 𝓝 z := hΩ.mem_nhds (mem_ball_zero_iff.2 hz1)
      exact ((hφ.continuousOn.continuousAt hm).congr
        (eventuallyEq_of_mem hm fun u hu => (if_pos hu).symm)).continuousWithinAt
    · have hz' : φ₀ z = 0 := if_neg fun hb => (mem_ball_zero_iff.1 hb).ne hz1
      rw [ContinuousWithinAt, hz', ← ball_union_sphere, nhdsWithin_union, tendsto_sup]
      constructor
      · refine Tendsto.congr' (f₁ := φ)
          (eventually_nhdsWithin_of_forall fun u hu => (if_pos hu).symm) ?_
        by_cases hzS : z ∈ S
        · refine squeeze_zero_norm' (a := fun u => 2 * w u) ?_ ?_
          · filter_upwards [self_mem_nhdsWithin] with u hu
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 u)]
            exact mul_le_mul_of_nonneg_right (hPb u hu) (hw0 u)
          · simpa [hwS z hzS] using
              ((hwc.tendsto z).mono_left nhdsWithin_le_nhds).const_mul 2
        · simpa using (hlim z hz1 hzS).mul ((hwc.tendsto z).mono_left nhdsWithin_le_nhds)
      · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu => ?_)
        exact (if_neg fun hb => (mem_ball_zero_iff.1 hb).ne (mem_sphere_zero_iff_norm.1 hu)).symm
  set G : ℂ → ℝ := fun z => (w z * ‖fderiv ℝ P z‖ + ‖fderiv ℝ w z‖) ^ 2
  set E : ℂ → ℝ := fun z => w z ^ 2 * ‖fderiv ℝ F z 1‖ ^ 2
  set q : ℝ → ℂ → ℝ := fun ε z => softRampDeriv ε (φ z) + softRampDeriv ε (-φ z)
  have hqc : ∀ ε > 0, ContinuousOn (q ε) Ω := fun ε hε =>
    ((continuous_softRampDeriv hε).comp_continuousOn hφ.continuousOn).add
      ((continuous_softRampDeriv hε).comp_continuousOn hφ.continuousOn.neg)
  have hq : ∀ ε > 0, ∀ z, q ε z ∈ Icc (0 : ℝ) 1 := fun ε hε z => by
    refine ⟨add_nonneg (softRampDeriv_mem_Icc hε _).1 (softRampDeriv_mem_Icc hε _).1, ?_⟩
    rcases le_total (φ z) 0 with h | h
    · simp only [q, softRampDeriv_eq_zero hε (h.trans hε.le), zero_add]
      exact (softRampDeriv_mem_Icc hε _).2
    · simp only [q, softRampDeriv_eq_zero hε ((neg_nonpos.2 h).trans hε.le), add_zero]
      exact (softRampDeriv_mem_Icc hε _).2
  have hd1 : ContinuousOn (fun z => fderiv ℝ F z 1) Ω :=
    (hF.continuousOn_fderiv_of_isOpen hΩ one_le_two).clm_apply continuousOn_const
  have hEc : ContinuousOn E Ω := (hw.continuousOn.pow 2).mul (hd1.norm.pow 2)
  have hbound : ∀ ε > 0, ∫⁻ z in Ω, ENNReal.ofReal (q ε z * E z) ≤
      ENNReal.ofReal (1024 * ∫ z in Ω, G z) := by
    intro ε hε
    set θ : ℝ → ℝ := fun t => softRamp ε t - softRamp ε (-t) with hθ
    set K : Set ℂ := {z ∈ closedBall (0 : ℂ) 1 | ε ≤ |φ₀ z|}
    have hK : IsCompact K := (isCompact_closedBall 0 1).of_isClosed_subset
      (hφ₀.abs.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici) inter_subset_left
    have hKΩ : K ⊆ Ω := fun z hz => by
      by_contra hzΩ
      have := hz.2
      rw [show φ₀ z = 0 from if_neg hzΩ, abs_zero] at this
      exact absurd this (not_le.2 hε)
    have hout : ∀ z ∈ Ω, z ∉ K → θ (φ z) = 0 ∧ q ε z = 0 := fun z hz hzK => by
      have h : |φ z| < ε := by
        by_contra! hcon
        exact hzK ⟨ball_subset_closedBall hz, by rwa [show φ₀ z = φ z from if_pos hz]⟩
      obtain ⟨h1, h2⟩ := abs_lt.1 h
      simp [θ, q, softRamp_eq_zero h2.le, softRamp_eq_zero (neg_le.1 h1.le),
        softRampDeriv_eq_zero hε h2.le, softRampDeriv_eq_zero hε (neg_le.1 h1.le)]
    have hθd : ∀ t, HasDerivAt θ (softRampDeriv ε t + softRampDeriv ε (-t)) t := fun t => by
      have h2 := (hasDerivAt_softRamp hε (-t)).comp t (hasDerivAt_neg t)
      exact ((hasDerivAt_softRamp hε t).sub h2).congr_deriv (by ring)
    have hθle : ∀ z, |θ (φ z)| ≤ |φ z| * q ε z := fun z => by
      rcases le_total (φ z) 0 with h | h
      · simp only [θ, q, softRamp_eq_zero (h.trans hε.le), softRampDeriv_eq_zero hε (h.trans hε.le),
          zero_sub, zero_add, abs_neg, abs_of_nonneg (softRamp_nonneg hε _), abs_of_nonpos h]
        exact softRamp_le_mul_deriv hε
      · have h' : -φ z ≤ ε := (neg_nonpos.2 h).trans hε.le
        simp only [θ, q, softRamp_eq_zero h', softRampDeriv_eq_zero hε h', sub_zero, add_zero,
          abs_of_nonneg (softRamp_nonneg hε _), abs_of_nonneg h]
        exact softRamp_le_mul_deriv hε
    set ψ : ℂ → ℝ := fun z => θ (φ z) * w z
    have hψ : ContDiffOn ℝ 1 ψ Ω :=
      (((contDiff_softRamp hε).sub ((contDiff_softRamp hε).comp contDiff_neg)).comp_contDiffOn
        hφ).mul hw
    have hint := setIntegral_wedge_eq_zero hΩ hK hKΩ hψ
      (fun z hz hzK => by simp [ψ, (hout z hz hzK).1]) him
    set I₀ : ℂ → ℝ := fun z => fderiv ℝ ψ z 1 * fderiv ℝ v z Complex.I -
      fderiv ℝ ψ z Complex.I * fderiv ℝ v z 1
    have hψd : ∀ z ∈ Ω, ∀ a, fderiv ℝ ψ z a = q ε z * w z ^ 2 * (fderiv ℝ F z a).re +
        (-(q ε z * w z ^ 2) * fderiv ℝ P z a +
          (q ε z * ((F z).re - P z) * w z + θ (φ z)) * fderiv ℝ w z a) := fun z hz a => by
      have hr : HasFDerivAt (fun y => (F y).re) (Complex.reCLM.comp (fderiv ℝ F z)) z :=
        Complex.reCLM.hasFDerivAt.comp z (hFd z hz).hasFDerivAt
      have hp := ((hP.contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
      have hw' := ((hw.contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
      have hph := (hr.sub hp).mul hw'
      have h := ((hθd (φ z)).comp_hasFDerivAt z hph).mul hw'
      rw [show ψ = (θ ∘ φ) * w from rfl, h.fderiv]
      simp only [Function.comp_apply, add_apply, smul_apply, sub_apply,
        ContinuousLinearMap.comp_apply, Complex.reCLM_apply, smul_eq_mul,
        Pi.sub_apply, q, φ]
      ring
    have hvd : ∀ z ∈ Ω, ∀ a, fderiv ℝ v z a = (fderiv ℝ F z a).im := fun z hz a => by
      have h : HasFDerivAt v (Complex.imCLM.comp (fderiv ℝ F z)) z :=
        Complex.imCLM.hasFDerivAt.comp z (hFd z hz).hasFDerivAt
      rw [h.fderiv]
      rfl
    have hpt : ∀ z ∈ Ω, q ε z * E z / 4 - 256 * G z ≤ I₀ z := by
      intro z hz
      set A := fderiv ℝ F z
      set p := ‖A 1‖
      set Q := q ε z
      set g := w z * ‖fderiv ℝ P z‖ + ‖fderiv ℝ w z‖
      obtain ⟨hQ0, hQ1⟩ := hq ε hε z
      have hwz := hw0 z
      set X : ℂ → ℝ := fun a => -(Q * w z ^ 2) * fderiv ℝ P z a +
        (Q * ((F z).re - P z) * w z + θ (φ z)) * fderiv ℝ w z a
      have hX : ∀ a : ℂ, ‖a‖ = 1 → |X a| ≤ 4 * Q * w z * g := fun a ha => by
        have h1 : |fderiv ℝ P z a| ≤ ‖fderiv ℝ P z‖ := by
          simpa [ha] using (fderiv ℝ P z).le_opNorm a
        have h2 : |fderiv ℝ w z a| ≤ ‖fderiv ℝ w z‖ := by
          simpa [ha] using (fderiv ℝ w z).le_opNorm a
        have h3 : |φ z| ≤ 2 * w z := by
          rw [abs_mul, abs_of_nonneg hwz]
          exact mul_le_mul_of_nonneg_right (hPb z hz) hwz
        have h4 : |Q * ((F z).re - P z) * w z + θ (φ z)| ≤ 4 * Q * w z := by
          refine (abs_add_le _ _).trans ?_
          have h5 : |θ (φ z)| ≤ 2 * w z * Q :=
            (hθle z).trans (mul_le_mul_of_nonneg_right h3 hQ0)
          rw [mul_assoc, abs_mul, abs_of_nonneg hQ0]
          linarith [mul_le_mul_of_nonneg_left h3 hQ0]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hQ0 (sq_nonneg _))]
        have h6 := mul_le_mul h4 h2 (abs_nonneg _) (by positivity)
        have h7 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hQ0 (sq_nonneg (w z)))
        simp only [g]
        nlinarith [norm_nonneg (fderiv ℝ P z), mul_nonneg (mul_nonneg hQ0 (sq_nonneg (w z)))
          (norm_nonneg (fderiv ℝ P z))]
      have hI : |(A Complex.I).im| ≤ 3 * p :=
        (Complex.abs_im_le_norm _).trans
          (by simpa using norm_apply_le_three_mul (hA z hz) Complex.I)
      have h1 : |(A 1).im| ≤ p := Complex.abs_im_le_norm _
      have hcross : |X 1 * (A Complex.I).im - X Complex.I * (A 1).im| ≤ 16 * Q * w z * g * p := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
        have hg0 : 0 ≤ 4 * Q * w z * g := by positivity
        nlinarith [mul_le_mul (hX 1 norm_one) hI (abs_nonneg _) hg0,
          mul_le_mul (hX Complex.I Complex.norm_I) h1 (abs_nonneg _) hg0, norm_nonneg (A 1)]
      have hJ := norm_sq_le_two_mul_jacobian (hA z hz)
      have hI₀ : I₀ z = Q * w z ^ 2 * jacobian A +
          (X 1 * (A Complex.I).im - X Complex.I * (A 1).im) := by
        simp only [I₀, hψd z hz, hvd z hz, jacobian, X, Q, A]
        ring
      rw [hI₀]
      show Q * (w z ^ 2 * p ^ 2) / 4 - 256 * g ^ 2 ≤ _
      have := neg_abs_le (X 1 * (A Complex.I).im - X Complex.I * (A 1).im)
      have h2 : Q * (w z * p / 2 - 16 * g) ^ 2 ≥ 0 := mul_nonneg hQ0 (sq_nonneg _)
      have h3 := mul_le_mul_of_nonneg_left hJ (mul_nonneg hQ0 (sq_nonneg (w z)))
      have h4 : Q * g ^ 2 ≤ g ^ 2 := mul_le_of_le_one_left (sq_nonneg g) hQ1
      nlinarith
    have hI0c : ContinuousOn I₀ Ω := by
      have h : ∀ a, ContinuousOn (fun z => fderiv ℝ ψ z a) Ω := fun a =>
        (hψ.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
      have h' : ∀ a, ContinuousOn (fun z => fderiv ℝ v z a) Ω := fun a =>
        (him.continuousOn_fderiv_of_isOpen hΩ one_le_two).clm_apply continuousOn_const
      exact ((h 1).mul (h' _)).sub ((h _).mul (h' 1))
    have hi : ∀ g : ℂ → ℝ, ContinuousOn g Ω → (∀ z ∈ Ω, z ∉ K → g z = 0) → IntegrableOn g Ω :=
      fun g hg hg0 => ((hg.mono hKΩ).integrableOn_compact hK).of_forall_sdiff_eq_zero
        hΩ.measurableSet fun z hz => hg0 z hz.1 hz.2
    have hqE : IntegrableOn (fun z => q ε z * E z) Ω :=
      hi _ ((hqc ε hε).mul hEc) fun z hz hzK => by simp [(hout z hz hzK).2]
    have hI0i : IntegrableOn I₀ Ω := hi _ hI0c fun z hz hzK => by
      have he : ψ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [hΩ.mem_nhds hz, hK.isClosed.isOpen_compl.mem_nhds hzK] with y hy hyK
        simp [ψ, (hout y hy hyK).1]
      simp [I₀, he.fderiv_eq]
    have hmono := setIntegral_mono_on (f := fun z => q ε z * E z / 4 - 256 * G z) (g := I₀)
      ((hqE.div_const 4).sub (hG.const_mul 256)) hI0i hΩ.measurableSet hpt
    rw [integral_sub (hqE.div_const 4) (hG.const_mul 256), integral_div, integral_const_mul]
      at hmono
    change _ ≤ ∫ z in Ω, I₀ z at hmono
    rw [show ∫ z in Ω, I₀ z = 0 from hint] at hmono
    rw [← ofReal_integral_eq_lintegral_ofReal hqE ((ae_restrict_iff' hΩ.measurableSet).2
      (Eventually.of_forall fun z _ =>
        mul_nonneg (hq ε hε z).1 (mul_nonneg (sq_nonneg _) (sq_nonneg _))))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  set δ : ℕ → ℝ := fun n => 1 / (n + 1)
  have hδ0 : ∀ n, 0 < δ n := fun n => Nat.one_div_pos_of_nat
  have hmeas : ∀ n, AEMeasurable (fun z => ENNReal.ofReal (q (δ n) z * E z))
      (volume.restrict Ω) := fun n =>
    (((hqc _ (hδ0 n)).mul hEc).aemeasurable hΩ.measurableSet).ennreal_ofReal
  calc ∫⁻ z in Ω, ENNReal.ofReal ({z | (F z).re ≠ P z ∧ 0 < w z}.indicator E z)
      ≤ ∫⁻ z in Ω, liminf (fun n => ENNReal.ofReal (q (δ n) z * E z)) atTop := by
        refine lintegral_mono_ae ((ae_restrict_iff' hΩ.measurableSet).2
          (Eventually.of_forall fun z _ => ?_))
        by_cases hz : (F z).re ≠ P z ∧ 0 < w z
        · rw [indicator_of_mem (show z ∈ {z | (F z).re ≠ P z ∧ 0 < w z} from hz)]
          have hφz : φ z ≠ 0 := mul_ne_zero (sub_ne_zero.2 hz.1) hz.2.ne'
          have ht : Tendsto (fun n => q (δ n) z) atTop (𝓝 1) := by
            have hδ : Tendsto δ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
              ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hδ0⟩
            rcases lt_or_gt_of_ne hφz with h | h
            · have := (tendsto_softRampDeriv (neg_pos.2 h)).comp hδ
              refine this.congr fun n => ?_
              simp [q, softRampDeriv_eq_zero (hδ0 n) (h.le.trans (hδ0 n).le)]
            · have := (tendsto_softRampDeriv h).comp hδ
              refine this.congr fun n => ?_
              simp [q, softRampDeriv_eq_zero (hδ0 n) ((neg_nonpos.2 h.le).trans (hδ0 n).le)]
          have ht' : Tendsto (fun n => ENNReal.ofReal (q (δ n) z * E z)) atTop
              (𝓝 (ENNReal.ofReal (1 * E z))) :=
            (ENNReal.continuous_ofReal.tendsto _).comp (ht.mul_const (E z))
          rw [ht'.liminf_eq, one_mul]
        · rw [indicator_of_notMem (show z ∉ {z | (F z).re ≠ P z ∧ 0 < w z} from hz)]
          simp
    _ ≤ liminf (fun n => ∫⁻ z in Ω, ENNReal.ofReal (q (δ n) z * E z)) atTop :=
        lintegral_liminf_le' hmeas
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall fun n => hbound _ (hδ0 n))

/-- **The bound of the integral.**  The derivative of an almost holomorphic map of the disc to
the strip with given boundary values has integral bounded by the boundary values alone. -/
theorem exists_integral_norm_fderiv_le {S : Finset ℂ} (hS : ∀ c ∈ S, ‖c‖ = 1) {P₀ : ℂ → ℝ}
    (h₀ : ContDiffOn ℝ 1 P₀ (ball 0 1)) (h₀b : ∀ z ∈ ball (0 : ℂ) 1, P₀ z ∈ Icc (0 : ℝ) 1)
    {C₀ : ℝ} (h₀d : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ P₀ z‖ ≤ C₀ * ∑ c ∈ S, ‖z - c‖⁻¹) :
    ∃ C : ℝ, ∀ (F : ℂ → ℂ) (T : ℂ → ℂ →L[ℝ] ℂ), ContDiffOn ℝ ∞ F (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ∀ a : ℂ, ‖T z a - Complex.I * a‖ ≤ 1 / 8 * ‖a‖) →
      (∀ z ∈ ball (0 : ℂ) 1, ∀ a : ℂ,
        fderiv ℝ F z (T z a) = Complex.I * fderiv ℝ F z a) →
      (∀ z ∈ ball (0 : ℂ) 1, (F z).re ∈ Icc (0 : ℝ) 1) →
      (∀ c : ℂ, ‖c‖ = 1 → c ∉ S →
        Tendsto (fun z => (F z).re - P₀ z) (𝓝[ball 0 1] c) (𝓝 0)) →
      IntegrableOn (fun z => ‖fderiv ℝ F z‖) (ball 0 1) ∧
        ∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ F z‖ ≤ C := by
  classical
  set Ω : Set ℂ := ball 0 1
  have hΩ : IsOpen Ω := isOpen_ball
  set Q : ℂ → ℂ := fun z => ∏ c ∈ S, (z - c) with hQ
  set w : ℂ → ℝ := fun z => Real.sqrt ‖Q z‖
  have hQd : ContDiff ℂ 1 Q := by simp only [hQ]; fun_prop
  have hne : ∀ z ∈ Ω, ∀ c ∈ S, z ≠ c := fun z hz c hc e =>
    (mem_ball_zero_iff.1 hz).ne (e ▸ hS c hc)
  have hQ0 : ∀ z ∈ Ω, Q z ≠ 0 := fun z hz =>
    Finset.prod_ne_zero_iff.2 fun c hc => sub_ne_zero.2 (hne z hz c hc)
  have hwc : Continuous w := Real.continuous_sqrt.comp hQd.continuous.norm
  have hw : ContDiffOn ℝ 1 w Ω := fun z hz =>
    ((((hQd.restrict_scalars ℝ).contDiffAt).norm ℝ (hQ0 z hz)).sqrt
      (norm_ne_zero_iff.2 (hQ0 z hz))).contDiffWithinAt
  have hwS : ∀ c ∈ (S : Set ℂ), w c = 0 := fun c hc => by
    have : Q c = 0 := Finset.prod_eq_zero (Finset.mem_coe.1 hc) (sub_self c)
    simp [w, this]
  have hwsq : ∀ z, w z ^ 2 = ∏ c ∈ S, ‖z - c‖ := fun z => by
    simp only [w, hQ, norm_prod]
    exact Real.sq_sqrt (Finset.prod_nonneg fun c _ => norm_nonneg _)
  have hwpos : ∀ z ∈ Ω, 0 < w z := fun z hz => Real.sqrt_pos.2 (norm_pos_iff.2 (hQ0 z hz))
  obtain ⟨K₁, hK₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    ((hQd.restrict_scalars ℝ).continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_prod_inv_le S
  set M : ℂ → ℝ := fun z => 1 + ∑ c ∈ S, ‖z - c‖⁻¹
  have hMi : IntegrableOn M Ω :=
    (integrableOn_const (s := Ω) (C := (1 : ℝ)) measure_ball_lt_top.ne).add
      (integrable_finsetSum S fun c _ => integrableOn_norm_sub_inv c)
  have hM0 : ∀ z, 0 ≤ M z := fun z =>
    add_nonneg zero_le_one (Finset.sum_nonneg fun c _ => by positivity)
  have hwinv : ∀ z ∈ Ω, (w z ^ 2)⁻¹ ≤ K₂ * M z := fun z hz => by
    rw [hwsq, ← Finset.prod_inv_distrib]
    exact hK₂ z fun hzS => hne z hz z hzS rfl
  set n := (S.card : ℝ)
  have hw2 : ∀ z ∈ Ω, ∀ c ∈ S, w z ^ 2 * (‖z - c‖⁻¹) ^ 2 ≤ 2 ^ S.card * ‖z - c‖⁻¹ := by
    intro z hz c hc
    have hzc : ‖z - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hne z hz c hc))
    rw [hwsq, ← Finset.mul_prod_erase S _ hc, sq, show ‖z - c‖ * (∏ d ∈ S.erase c, ‖z - d‖) *
      (‖z - c‖⁻¹ * ‖z - c‖⁻¹) = (∏ d ∈ S.erase c, ‖z - d‖) * ‖z - c‖⁻¹ by field_simp]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc ∏ d ∈ S.erase c, ‖z - d‖ ≤ ∏ _d ∈ S.erase c, (2 : ℝ) := by
          refine Finset.prod_le_prod (fun d _ => norm_nonneg _) fun d hd => ?_
          linarith [norm_sub_le z d, mem_ball_zero_iff.1 hz, hS d (Finset.mem_of_mem_erase hd)]
      _ ≤ 2 ^ S.card := by
          rw [Finset.prod_const]
          exact pow_le_pow_right₀ one_le_two (Finset.card_le_card (Finset.erase_subset c S))
  set L : ℝ := |C₀| * n * (|C₀| * 2 ^ S.card) * 3 + 12 * 2 ^ S.card + 3 * K₁ ^ 2 * K₂
  have hwle : ∀ z ∈ Ω, w z ^ 2 ≤ 2 ^ S.card := fun z hz => by
    rw [hwsq, ← Finset.prod_const]
    refine Finset.prod_le_prod (fun d _ => norm_nonneg _) fun d hd => ?_
    linarith [norm_sub_le z d, mem_ball_zero_iff.1 hz, hS d hd]
  have hdw : ∀ z ∈ Ω, ‖fderiv ℝ w z‖ ^ 2 ≤ K₁ ^ 2 * (w z ^ 2)⁻¹ := fun z hz => by
    have hd : DifferentiableAt ℝ (fun y => ‖Q y‖) z :=
      (((hQd.restrict_scalars ℝ).contDiffAt).norm ℝ (hQ0 z hz)).differentiableAt one_ne_zero
    have hQz := ((hQd.restrict_scalars ℝ).differentiable one_ne_zero z)
    have hn : ‖fderiv ℝ (fun y => ‖Q y‖) z‖ ≤ K₁ := by
      rw [show (fun y => ‖Q y‖) = norm ∘ Q from rfl, fderiv_comp z
        ((contDiffAt_norm (n := 1) ℝ (hQ0 z hz)).differentiableAt one_ne_zero) hQz]
      have h1 : ‖fderiv ℝ (norm : ℂ → ℝ) (Q z)‖ ≤ (1 : NNReal) :=
        norm_fderiv_le_of_lipschitz ℝ lipschitzWith_one_norm
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul h1 (hK₁ z (ball_subset_closedBall hz)) (norm_nonneg _) (by simp)).trans_eq
          (by simp))
    rw [fderiv_sqrt hd (norm_ne_zero_iff.2 (hQ0 z hz)), norm_smul, mul_pow, mul_comm]
    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn 2) ?_ (sq_nonneg _) (sq_nonneg _)
    have hp : 0 < w z := hwpos z hz
    rw [Real.norm_eq_abs, sq_abs, div_pow, mul_pow, one_pow, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (w z)])
  have hGle : ∀ (P : ℂ → ℝ) (z : ℂ), z ∈ Ω → ‖fderiv ℝ P z‖ ≤ ‖fderiv ℝ P₀ z‖ + 2 →
      (w z * ‖fderiv ℝ P z‖ + ‖fderiv ℝ w z‖) ^ 2 ≤ L * M z := by
    intro P z hz hP
    have hwz := (hwpos z hz).le
    set a := w z * (|C₀| * ∑ c ∈ S, ‖z - c‖⁻¹)
    have hle : w z * ‖fderiv ℝ P z‖ + ‖fderiv ℝ w z‖ ≤ a + 2 * w z + ‖fderiv ℝ w z‖ := by
      refine add_le_add ?_ le_rfl
      calc w z * ‖fderiv ℝ P z‖ ≤ w z * (|C₀| * ∑ c ∈ S, ‖z - c‖⁻¹ + 2) := by
            refine mul_le_mul_of_nonneg_left (hP.trans (add_le_add ((h₀d z hz).trans ?_) le_rfl))
              hwz
            exact mul_le_mul_of_nonneg_right (le_abs_self C₀)
              (Finset.sum_nonneg fun c _ => by positivity)
        _ = a + 2 * w z := by simp only [a]; ring
    have ha : a ^ 2 ≤ |C₀| * n * (|C₀| * 2 ^ S.card) * ∑ c ∈ S, ‖z - c‖⁻¹ := by
      calc a ^ 2 = |C₀| ^ 2 * w z ^ 2 * (∑ c ∈ S, ‖z - c‖⁻¹) ^ 2 := by simp only [a]; ring
        _ ≤ |C₀| ^ 2 * w z ^ 2 * (n * ∑ c ∈ S, (‖z - c‖⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (by positivity)
        _ = |C₀| ^ 2 * n * ∑ c ∈ S, w z ^ 2 * (‖z - c‖⁻¹) ^ 2 := by rw [← Finset.mul_sum]; ring
        _ ≤ |C₀| ^ 2 * n * ∑ c ∈ S, 2 ^ S.card * ‖z - c‖⁻¹ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (hw2 z hz)) (by positivity)
        _ = _ := by rw [← Finset.mul_sum]; ring
    have hsq : (w z * ‖fderiv ℝ P z‖ + ‖fderiv ℝ w z‖) ^ 2 ≤
        3 * a ^ 2 + 12 * w z ^ 2 + 3 * ‖fderiv ℝ w z‖ ^ 2 := by
      refine (pow_le_pow_left₀ (by positivity) hle 2).trans ?_
      nlinarith [sq_nonneg (a - 2 * w z), sq_nonneg (a - ‖fderiv ℝ w z‖),
        sq_nonneg (2 * w z - ‖fderiv ℝ w z‖)]
    refine hsq.trans ?_
    have h1 : ∑ c ∈ S, ‖z - c‖⁻¹ ≤ M z := le_add_of_nonneg_left zero_le_one
    have h2 : 1 ≤ M z := le_add_of_nonneg_right (Finset.sum_nonneg fun c _ => by positivity)
    have h3 := (hdw z hz).trans (mul_le_mul_of_nonneg_left (hwinv z hz) (sq_nonneg K₁))
    have h4 := ha.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have h5 : 12 * w z ^ 2 ≤ 12 * 2 ^ S.card * M z := by
      calc 12 * w z ^ 2 ≤ 12 * 2 ^ S.card * 1 := by linarith [hwle z hz]
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    simp only [L]
    nlinarith
  refine ⟨3 / 2 * (2 * (1024 * (L * ∫ z in Ω, M z))) + 3 / 2 * (K₂ * ∫ z in Ω, M z),
    fun F T hF hT heq hre hlim => ?_⟩
  have hF2 : ContDiffOn ℝ 2 F Ω := hF.of_le (WithTop.coe_le_coe.2 (by exact le_top))
  have hA : ∀ z ∈ Ω, ‖fderiv ℝ F z Complex.I - Complex.I * fderiv ℝ F z 1‖ ≤
      1 / 4 * ‖fderiv ℝ F z 1‖ := fun z hz => norm_apply_I_sub_le (hT z hz) (heq z hz)
  set E : ℂ → ℝ := fun z => w z ^ 2 * ‖fderiv ℝ F z 1‖ ^ 2
  have hdc : ContinuousOn (fderiv ℝ F) Ω := hF2.continuousOn_fderiv_of_isOpen hΩ one_le_two
  have hEc : ContinuousOn E Ω :=
    (hw.continuousOn.pow 2).mul (((hdc.clm_apply continuousOn_const).norm).pow 2)
  set P₁ : ℂ → ℝ := fun z => P₀ z + (1 - ‖z‖ ^ 2)
  have hP₁ : ContDiffOn ℝ 1 P₁ Ω :=
    h₀.add ((contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn)
  have key : ∀ P : ℂ → ℝ, ContDiffOn ℝ 1 P Ω → (∀ z ∈ Ω, |(F z).re - P z| ≤ 2) →
      (∀ c : ℂ, ‖c‖ = 1 → c ∉ S → Tendsto (fun z => (F z).re - P z) (𝓝[Ω] c) (𝓝 0)) →
      (∀ z ∈ Ω, ‖fderiv ℝ P z‖ ≤ ‖fderiv ℝ P₀ z‖ + 2) →
      ∫⁻ z in Ω, ENNReal.ofReal ({z | (F z).re ≠ P z ∧ 0 < w z}.indicator E z) ≤
        ENNReal.ofReal (1024 * (L * ∫ z in Ω, M z)) := fun P hP hPb hPl hPd => by
    have hc : ContinuousOn (fun z => (w z * ‖fderiv ℝ P z‖ + ‖fderiv ℝ w z‖) ^ 2) Ω :=
      ((hw.continuousOn.mul (hP.continuousOn_fderiv_of_isOpen hΩ le_rfl).norm).add
        (hw.continuousOn_fderiv_of_isOpen hΩ le_rfl).norm).pow 2
    have hi : IntegrableOn (fun z => (w z * ‖fderiv ℝ P z‖ + ‖fderiv ℝ w z‖) ^ 2) Ω := by
      refine (hMi.const_mul L).mono' (hc.aestronglyMeasurable hΩ.measurableSet)
        ((ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun z hz => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hGle P z hz (hPd z hz)
    refine (lintegral_weight_mul_energy_le hF2 hA hP hPb hPl hw hwc (fun z => Real.sqrt_nonneg _)
      hwS hi).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    rw [← integral_const_mul]
    exact setIntegral_mono_on hi (hMi.const_mul L) hΩ.measurableSet
      fun z hz => hGle P z hz (hPd z hz)
  have hk0 := key P₀ h₀ (fun z hz => abs_le.2 ⟨by linarith [(hre z hz).1, (h₀b z hz).2],
    by linarith [(hre z hz).2, (h₀b z hz).1]⟩) hlim fun z _ => le_add_of_nonneg_right zero_le_two
  have hk1 := key P₁ hP₁ (fun z hz => by
      have h1 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz).le
      simp only [P₁]
      refine abs_le.2 ⟨?_, ?_⟩ <;>
        linarith [sq_nonneg ‖z‖, (hre z hz).1, (hre z hz).2, (h₀b z hz).1, (h₀b z hz).2])
    (fun c hc hcS => by
      have h : Tendsto (fun z : ℂ => 1 - ‖z‖ ^ 2) (𝓝[Ω] c) (𝓝 0) := by
        have hcont : Continuous fun z : ℂ => 1 - ‖z‖ ^ 2 := by fun_prop
        have := (hcont.tendsto c).mono_left (nhdsWithin_le_nhds (s := Ω))
        simpa [hc] using this
      simpa [P₁, sub_add_eq_sub_sub] using (hlim c hc hcS).sub h)
    (fun z hz => by
      have h₀' := ((h₀.contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
      have h1 : HasFDerivAt P₁ _ z :=
        h₀'.add ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub 1)
      rw [h1.fderiv]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_neg, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, innerSL_apply_norm, Nat.cast_ofNat,
        Real.norm_two]
      linarith [mem_ball_zero_iff.1 hz])
  have hcover : ∀ z ∈ Ω, ENNReal.ofReal (E z) ≤
      ENNReal.ofReal ({z | (F z).re ≠ P₀ z ∧ 0 < w z}.indicator E z) +
        ENNReal.ofReal ({z | (F z).re ≠ P₁ z ∧ 0 < w z}.indicator E z) := fun z hz => by
    by_cases h : (F z).re ≠ P₀ z
    · rw [indicator_of_mem (show z ∈ {z | (F z).re ≠ P₀ z ∧ 0 < w z} from ⟨h, hwpos z hz⟩)]
      exact le_self_add
    · have h' : (F z).re ≠ P₁ z := fun e => by
        rw [not_not.1 h] at e
        have : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz) two_ne_zero
        simp only [P₁] at e
        linarith
      rw [indicator_of_mem (show z ∈ {z | (F z).re ≠ P₁ z ∧ 0 < w z} from ⟨h', hwpos z hz⟩)]
      exact le_add_self
  set R : ℝ := 1024 * (L * ∫ z in Ω, M z)
  have hL0 : 0 ≤ L := by positivity
  have hR : 0 ≤ R :=
    mul_nonneg (by norm_num) (mul_nonneg hL0 (setIntegral_nonneg hΩ.measurableSet fun z _ => hM0 z))
  have hmeas : AEMeasurable (fun z =>
      ENNReal.ofReal ({z | (F z).re ≠ P₀ z ∧ 0 < w z}.indicator E z)) (volume.restrict Ω) := by
    have ho : IsOpen ({z | (F z).re ≠ P₀ z ∧ 0 < w z} ∩ Ω) := by
      have h1 := ((Complex.continuous_re.comp_continuousOn hF.continuousOn).sub
        h₀.continuousOn).isOpen_inter_preimage hΩ (isOpen_compl_singleton (x := (0 : ℝ)))
      convert h1.inter (isOpen_lt continuous_const hwc) using 1
      ext z
      simp [sub_ne_zero]
      tauto
    refine (((hEc.aemeasurable hΩ.measurableSet).indicator ho.measurableSet).congr
      ?_).ennreal_ofReal
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    by_cases h : z ∈ {z | (F z).re ≠ P₀ z ∧ 0 < w z}
    · rw [indicator_of_mem h, indicator_of_mem (mem_inter h hz)]
    · rw [indicator_of_notMem h, indicator_of_notMem fun hh => h hh.1]
  have hlE : ∫⁻ z in Ω, ENNReal.ofReal (E z) ≤ ENNReal.ofReal (2 * R) := by
    calc ∫⁻ z in Ω, ENNReal.ofReal (E z) ≤ _ := lintegral_mono_ae
          ((ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall hcover))
      _ = _ := lintegral_add_left' hmeas _
      _ ≤ ENNReal.ofReal R + ENNReal.ofReal R := add_le_add hk0 hk1
      _ = _ := by rw [← ENNReal.ofReal_add hR hR, two_mul]
  have hE0 : 0 ≤ᵐ[volume.restrict Ω] E :=
    Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hEm : AEStronglyMeasurable E (volume.restrict Ω) :=
    hEc.aestronglyMeasurable hΩ.measurableSet
  have hEi : IntegrableOn E Ω :=
    ⟨hEm, (hasFiniteIntegral_iff_ofReal hE0).2 (hlE.trans_lt ENNReal.ofReal_lt_top)⟩
  have hEint : ∫ z in Ω, E z ≤ 2 * R := by
    rw [integral_eq_lintegral_of_nonneg_ae hE0 hEm]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlE
  set B : ℂ → ℝ := fun z => 3 / 2 * E z + 3 / 2 * (K₂ * M z)
  have hBi : IntegrableOn B Ω := (hEi.const_mul _).add ((hMi.const_mul K₂).const_mul _)
  have hle : ∀ z ∈ Ω, ‖fderiv ℝ F z‖ ≤ B z := fun z hz => by
    have h1 : ‖fderiv ℝ F z‖ ≤ 3 * ‖fderiv ℝ F z 1‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        fun a => norm_apply_le_three_mul (hA z hz) a
    have hp := hwpos z hz
    have h2 : 2 * ‖fderiv ℝ F z 1‖ ≤ E z + (w z ^ 2)⁻¹ := by
      have h3 : w z * ‖fderiv ℝ F z 1‖ * (w z)⁻¹ = ‖fderiv ℝ F z 1‖ := by field_simp
      have h4 := sq_nonneg (w z * ‖fderiv ℝ F z 1‖ - (w z)⁻¹)
      simp only [E]
      rw [← inv_pow]
      nlinarith
    simp only [B]
    linarith [hwinv z hz]
  have hi : IntegrableOn (fun z => ‖fderiv ℝ F z‖) Ω := by
    refine hBi.mono' (hdc.norm.aestronglyMeasurable hΩ.measurableSet)
      ((ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun z hz => ?_))
    rw [norm_norm]
    exact hle z hz
  refine ⟨hi, (setIntegral_mono_on hi hBi hΩ.measurableSet hle).trans ?_⟩
  simp only [B]
  rw [integral_add (hEi.const_mul _) ((hMi.const_mul K₂).const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul]
  linarith

end FloerTheory.BorderedNice
