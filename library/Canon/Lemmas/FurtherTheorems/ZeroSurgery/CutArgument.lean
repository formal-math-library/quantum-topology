/-
The argument cut along the positive half-line, and the difference of two of them.
-/
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The argument cut along the positive half-line

The argument of a complex number with values in `(0, 2π]` jumps along the positive half-line only.
If a function of a real and a complex variable is positive exactly where the complex variable is,
and crosses the half-line in the same direction, the difference of the two arguments is smooth.

## Main definition

* `FurtherTheorems.ZeroSurgery.cutArg`

## Main results

* `FurtherTheorems.ZeroSurgery.exp_cutArg`
* `FurtherTheorems.ZeroSurgery.contDiffAt_cutArg_sub`
-/

open Set Filter Metric
open scoped Topology ContDiff Real

noncomputable section

namespace FurtherTheorems.ZeroSurgery

/-- The argument with values in `(0, 2π]`. -/
def cutArg (z : ℂ) : ℝ := Complex.arg (-z) + π

/-- The direction of a complex number by its argument. -/
theorem exp_cutArg {z : ℂ} (hz : z ≠ 0) :
    Complex.exp ((cutArg z : ℝ) * Complex.I) = z / (‖z‖ : ℂ) := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  have h := Complex.norm_mul_exp_arg_mul_I (-z)
  rw [norm_neg] at h
  rw [cutArg, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, eq_div_iff hn]
  linear_combination -h

theorem cutArg_pos (z : ℂ) : 0 < cutArg z := by
  have := Complex.neg_pi_lt_arg (-z)
  rw [cutArg]
  linarith

theorem cutArg_le (z : ℂ) : cutArg z ≤ 2 * π := by
  have := Complex.arg_le_pi (-z)
  rw [cutArg]
  linarith

/-- The argument is `2π` on the positive half-line only. -/
theorem cutArg_eq_two_pi_iff {z : ℂ} : cutArg z = 2 * π ↔ 0 < z.re ∧ z.im = 0 := by
  rw [cutArg, two_mul, add_left_inj, Complex.arg_eq_pi_iff]
  simp

/-- To the right of the imaginary axis the argument is the principal one or that plus `2π`. -/
theorem cutArg_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    cutArg z = Complex.arg z + if 0 < z.im then 0 else 2 * π := by
  rw [cutArg]
  split_ifs with h
  · rw [Complex.arg_neg_eq_arg_sub_pi_iff.2 (.inl h)]
    ring
  · rw [Complex.arg_neg_eq_arg_add_pi_iff.2 ((not_lt.1 h).lt_or_eq.imp_right fun h => ⟨h, hz⟩)]
    ring

/-- The principal argument is smooth off the negative half-line. -/
theorem contDiffAt_arg {z : ℂ} (hz : z ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ Complex.arg z :=
  (Complex.imCLM.contDiff.contDiffAt.comp z
    ((Complex.contDiffAt_log hz).restrict_scalars ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun w => (Complex.log_im w).symm)

/-- The cut argument is smooth off the positive half-line. -/
theorem contDiffAt_cutArg {z : ℂ} (hz : -z ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ cutArg z :=
  ((contDiffAt_arg hz).comp z contDiff_neg.contDiffAt).add contDiffAt_const

/-- A function that is real on the real axis and leaves it upwards has an imaginary part of the
sign of that of its variable. -/
theorem eventually_im_pos_iff {h : ℝ × ℂ → ℂ} {t₀ s₀ : ℝ} (hh : ContDiffAt ℝ 1 h (t₀, (s₀ : ℂ)))
    (hreal : ∀ᶠ q : ℝ × ℝ in 𝓝 (t₀, s₀), (h (q.1, (q.2 : ℂ))).im = 0)
    (hpos : 0 < (fderiv ℝ h (t₀, (s₀ : ℂ)) (0, Complex.I)).im) :
    ∀ᶠ q in 𝓝 ((t₀, (s₀ : ℂ)) : ℝ × ℂ), (0 < (h q).im ↔ 0 < q.2.im) := by
  have h1 : ∀ᶠ q in 𝓝 ((t₀, (s₀ : ℂ)) : ℝ × ℂ), DifferentiableAt ℝ h q ∧
      0 < (fderiv ℝ h q (0, Complex.I)).im := by
    have hc : ContinuousAt (fun q => (fderiv ℝ h q (0, Complex.I)).im) (t₀, (s₀ : ℂ)) :=
      Complex.continuous_im.continuousAt.comp
        ((hh.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const)
    filter_upwards [hh.eventually (by simp), hc.eventually_const_lt hpos] with q h1 h2
    exact ⟨h1.differentiableAt (by simp), h2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨η, hη, hreal⟩ := Metric.eventually_nhds_iff_ball.1 hreal
  filter_upwards [ball_mem_nhds _ hε, ball_mem_nhds _ hη] with q hq hq'
  obtain ⟨t, w⟩ := q
  rw [← ball_prod_same, mem_prod] at hq hq'
  obtain ⟨ht, hw⟩ : t ∈ ball t₀ ε ∧ w ∈ ball (s₀ : ℂ) ε := hq
  obtain ⟨ht', hw'⟩ : t ∈ ball t₀ η ∧ w ∈ ball (s₀ : ℂ) η := hq'
  let γ : ℝ → ℂ := fun y => w.re + y • Complex.I
  have hγ : ∀ y, HasDerivAt γ Complex.I y := fun y => by
    simpa [γ] using (((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add
      (w.re : ℂ))
  let D : Set ℝ := γ ⁻¹' ball (s₀ : ℂ) ε
  have hD : Convex ℝ D := ((convex_ball (s₀ : ℂ) ε).translate_preimage_right
    (w.re : ℂ)).linear_preimage (LinearMap.toSpanSingleton ℝ ℂ Complex.I)
  have hf : ∀ y ∈ D, HasDerivAt (fun y => (h (t, γ y)).im)
      (fderiv ℝ h (t, γ y) (0, Complex.I)).im y := fun y hy => by
    have hmem : ((t, γ y) : ℝ × ℂ) ∈ ball (t₀, (s₀ : ℂ)) ε := by
      rw [← ball_prod_same]
      exact ⟨ht, hy⟩
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt y
      ((hball _ hmem).1.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y t).prodMk (hγ y)))
  have hmono : StrictMonoOn (fun y => (h (t, γ y)).im) D := by
    refine strictMonoOn_of_deriv_pos hD (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
      fun y hy => ?_
    have hy' := interior_subset hy
    rw [(hf y hy').deriv]
    refine (hball _ ?_).2
    rw [← ball_prod_same]
    exact ⟨ht, hy'⟩
  have hwγ : γ w.im = w := by simp [γ]
  have hre : ∀ r : ℝ, w ∈ ball (s₀ : ℂ) r → |w.re - s₀| < r := fun r h => by
    rw [mem_ball, dist_eq_norm] at h
    simpa using (Complex.abs_re_le_norm _).trans_lt h
  have h0D : (0 : ℝ) ∈ D := by
    show γ 0 ∈ ball (s₀ : ℂ) ε
    rw [mem_ball, dist_eq_norm]
    simpa [γ, ← Complex.ofReal_sub, Complex.norm_real] using hre ε hw
  have h0 : (h (t, γ 0)).im = 0 := by
    have := hreal (t, w.re) (by
      rw [← ball_prod_same]
      exact ⟨ht', by rw [mem_ball, Real.dist_eq]; exact hre η hw'⟩)
    simpa [γ] using this
  have key := hmono.lt_iff_lt h0D (show w.im ∈ D from mem_preimage.2 (hwγ.symm ▸ hw))
  simpa only [h0, hwγ] using key

/-- **The difference of two cut arguments is smooth** at a point where the function is positive
exactly if the variable is, and leaves the half-line upwards. -/
theorem contDiffAt_cutArg_sub {h : ℝ × ℂ → ℂ} {q₀ : ℝ × ℂ} (hh : ContDiffAt ℝ ∞ h q₀)
    (hq : q₀.2 ≠ 0) (hne : h q₀ ≠ 0)
    (hiff : ∀ᶠ q in 𝓝 q₀, (0 < (h q).re ∧ (h q).im = 0) ↔ 0 < q.2.re ∧ q.2.im = 0)
    (hpos : 0 < q₀.2.re → q₀.2.im = 0 → 0 < (fderiv ℝ h q₀ (0, Complex.I)).im) :
    ContDiffAt ℝ ∞ (fun q => cutArg q.2 - cutArg (h q)) q₀ := by
  have hslit : ∀ {z : ℂ}, z ≠ 0 → ¬ (0 < z.re ∧ z.im = 0) → -z ∈ Complex.slitPlane :=
    fun {z} hz hn => by
      rw [Complex.mem_slitPlane_iff]
      by_contra! h'
      simp only [Complex.neg_re, Complex.neg_im, neg_eq_zero] at h'
      refine hn ⟨lt_of_le_of_ne (by linarith [h'.1]) fun h0 => hz ?_, h'.2⟩
      exact Complex.ext h0.symm h'.2
  by_cases hc : 0 < q₀.2.re ∧ q₀.2.im = 0
  · obtain ⟨t₀, w₀⟩ := q₀
    obtain ⟨s₀, rfl⟩ : ∃ s₀ : ℝ, (s₀ : ℂ) = w₀ :=
      ⟨w₀.re, Complex.ext rfl (by simpa using hc.2.symm)⟩
    have hs : 0 < s₀ := by simpa using hc.1
    obtain ⟨hre, him⟩ := hiff.self_of_nhds.2 hc
    have hpre : Tendsto (fun q : ℝ × ℝ => (q.1, (q.2 : ℂ))) (𝓝 (t₀, s₀)) (𝓝 (t₀, (s₀ : ℂ))) := by
      have : Continuous fun q : ℝ × ℝ => (q.1, (q.2 : ℂ)) := by fun_prop
      exact this.tendsto _
    have hreal : ∀ᶠ q : ℝ × ℝ in 𝓝 (t₀, s₀), (h (q.1, (q.2 : ℂ))).im = 0 := by
      filter_upwards [hpre.eventually hiff, (isOpen_lt continuous_const continuous_snd).mem_nhds
        (show 0 < ((t₀, s₀) : ℝ × ℝ).2 from hs)] with q h1 h2
      exact (h1.2 ⟨by simpa using h2, by simp⟩).2
    have hsign := eventually_im_pos_iff (hh.of_le (by simp)) hreal (hpos hc.1 hc.2)
    have hs1 : ((s₀ : ℂ)) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (.inl hc.1)
    have hs2 : h (t₀, (s₀ : ℂ)) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (.inl hre)
    refine (((contDiffAt_arg hs1).comp (t₀, (s₀ : ℂ)) contDiffAt_snd).sub
      ((contDiffAt_arg hs2).comp (t₀, (s₀ : ℂ)) hh)).congr_of_eventuallyEq ?_
    filter_upwards [hsign,
      (Complex.continuous_re.continuousAt.comp hh.continuousAt).eventually_const_lt hre,
      (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)).mem_nhds
        (show 0 < ((t₀, (s₀ : ℂ)) : ℝ × ℂ).2.re from hc.1)] with q h1 h2 h3
    have h2' : 0 < (h q).re := h2
    have h3' : 0 < q.2.re := h3
    rw [cutArg_of_re_pos h2', cutArg_of_re_pos h3', Function.comp_apply, Function.comp_apply]
    simp only [h1]
    ring
  · exact ((contDiffAt_cutArg (hslit hq hc)).comp q₀ contDiffAt_snd).sub
      ((contDiffAt_cutArg (hslit hne fun h' => hc (hiff.self_of_nhds.1 h'))).comp q₀ hh)

end FurtherTheorems.ZeroSurgery
