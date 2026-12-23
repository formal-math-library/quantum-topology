/-
The log-sine integral: two formulas.
-/
import Canon.Lemmas.Links.SixJ.PhaseFunction
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.SummandLimit

/-!
# The log-sine integral

The antiderivative of `log sin (π v)` that vanishes at `0` is given in two ways on the strip of the
complex numbers `v` whose real part is between `0` and `1`.
`QuantumGroup.SixJAsymptotic.sinPotential` integrates the logarithms of the factors of Euler's
product for the sine, and `Published.SixJ.logSineIntegral` is an integral along a segment. They are
the same function.

## Main results

* `Published.Links.LogSineIntegral.sinLog_eq`: the logarithm of Euler's product is the principal
  value of `log sin (π v)`.
* `Published.Links.LogSineIntegral.sinPotential_eq`: the two antiderivatives are equal.
* `Published.Links.LogSineIntegral.sinLog_eq_logSine`, `sinPotential_eq_of_im_ne_zero`: the same off
  the real line, for a real part between `-1` and `1`.
-/

open Complex Filter Set Topology

open scoped Real

namespace Published.Links.LogSineIntegral

open QuantumGroup.SixJAsymptotic Published.SixJ

variable {v : ℂ}

/-- On the strip the logarithm of the sine by Euler's product is the principal value. -/
theorem sinLog_eq (h0 : 0 < v.re) (h1 : v.re < 1) : sinLog v = log (sin (π * v)) := by
  have hu : v ∈ unitStrip := abs_lt.2 ⟨by linarith, h1⟩
  have hv : v ≠ 0 := fun h => h0.ne' (by simp [h])
  have him {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) (h2 : 0 ≤ w.im) : |(sinLog w).im| ≤ π / 2 := by
    rw [sinLog_im h0.le h1 h2 fun h => h0.ne' (by simp [h])]
    exact abs_le.2 (sineAngle_mem ⟨h0.le, h1.le⟩)
  have hi : |(sinLog v).im| ≤ π / 2 := by
    rcases le_or_gt 0 v.im with h | h
    · exact him h0 h1 h
    · have := him (w := (starRingEnd ℂ) v) (by simpa using h0) (by simpa using h1)
        (by simpa using h.le)
      rwa [(sinLog_conj hu (.inl h0)).1, conj_im, abs_neg] at this
  rw [abs_le] at hi
  rw [← exp_sinLog hu hv, log_exp] <;> linarith [Real.pi_pos]

/-- On the strip of the complex numbers whose real part is between `0` and `1`, the function
`QuantumGroup.SixJAsymptotic.sinPotential` is the log-sine integral
`Published.SixJ.logSineIntegral`. -/
theorem sinPotential_eq (h0 : 0 < v.re) (h1 : v.re < 1) : sinPotential v = logSineIntegral v := by
  let s : Set ℂ := re ⁻¹' Ioo 0 1
  have hs : IsOpen s := isOpen_Ioo.preimage continuous_re
  have hd1 {w : ℂ} (hw : w ∈ s) : HasDerivAt sinPotential (log (sin (π * w))) w := by
    rw [← sinLog_eq hw.1 hw.2]
    exact hasDerivAt_sinPotential (abs_lt.2 ⟨by linarith [hw.1], hw.2⟩) (.inl hw.1)
  have hd2 {w : ℂ} (hw : w ∈ s) : HasDerivAt logSineIntegral (log (sin (π * w))) w :=
    hasDerivAt_logSineIntegral hw.1 hw.2
  obtain ⟨a, ha⟩ := hs.exists_eq_add_of_deriv_eq
    ((convex_Ioo (0 : ℝ) 1).linear_preimage reLm).isPreconnected
    (fun w hw => (hd1 hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd2 hw).differentiableAt.differentiableWithinAt)
    fun w hw => (hd1 hw).deriv.trans (hd2 hw).deriv.symm
  have hx : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have h1' : Tendsto (fun x : ℝ => sinPotential x) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => sinRate x) (𝓝[>] 0) (𝓝 (sinRate 0)) := by
      have := (continuousOn_sinRate.continuousAt (isOpen_unitStrip.mem_nhds
        (show (0 : ℂ) ∈ unitStrip by simp [unitStrip]))).tendsto
      exact this.comp ((continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds)
    have h0 : sinRate 0 = 0 := by simp [sinRate, sinPotential, sincPrim, sinPrimTerm]
    rw [h0] at h
    refine ((continuous_ofReal.tendsto' 0 0 ofReal_zero).comp h).congr' ?_
    filter_upwards [hx] with x hx
    exact ofReal_sinPotential hx.1 hx.2
  have h2' : Tendsto (fun x : ℝ => logSineIntegral x) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun x : ℝ =>
        ((π⁻¹ * ∫ u in (0 : ℝ)..π * x, Real.log (Real.sin u) : ℝ) : ℂ) :=
      continuous_ofReal.comp (continuous_const.mul ((intervalIntegral.continuous_primitive
        (fun _ _ => intervalIntegrable_log_sin) 0).comp (continuous_const.mul continuous_id)))
    refine ((h.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hx] with x hx
    exact (logSineIntegral_ofReal hx.1.le hx.2.le).symm
  have ha0 : (0 : ℂ) = 0 + a := tendsto_nhds_unique (h1'.congr' (by
    filter_upwards [hx] with x hx
    exact ha (by simpa [s] using hx))) (h2'.add_const a)
  rw [zero_add] at ha0
  exact (ha ⟨h0, h1⟩).trans (by simp [← ha0])

/-- Two functions with the same derivative off the real line that agree if the real part is between
`0` and `1` also agree off the real line if the real part is between `-1` and `1`. -/
theorem eq_of_hasDerivAt {f g f' : ℂ → ℂ}
    (hf : ∀ w ∈ unitStrip, w.im ≠ 0 → HasDerivAt f (f' w) w)
    (hg : ∀ w ∈ unitStrip, w.im ≠ 0 → HasDerivAt g (f' w) w)
    (h : ∀ w : ℂ, 0 < w.re → w.re < 1 → f w = g w) (hv : v ∈ unitStrip) (hi : v.im ≠ 0) :
    f v = g v := by
  let s : Set ℂ := unitStrip ∩ {w | 0 < v.im * w.im}
  have hs : IsOpen s :=
    isOpen_unitStrip.inter (isOpen_lt continuous_const (continuous_const.mul continuous_im))
  have hc : Convex ℝ s := by
    have h1 : unitStrip = reLm ⁻¹' Ioo (-1) 1 :=
      Set.ext fun w => show |w.re| < 1 ↔ -1 < w.re ∧ w.re < 1 from abs_lt
    refine Convex.inter ?_ ((convex_Ioi (0 : ℝ)).linear_preimage (v.im • imLm))
    rw [h1]
    exact (convex_Ioo _ _).linear_preimage _
  have hne {w : ℂ} (hw : w ∈ s) : w.im ≠ 0 := fun h => by simpa [h] using hw.2
  obtain ⟨a, ha⟩ := hs.exists_eq_add_of_deriv_eq hc.isPreconnected
    (fun w hw => (hf w hw.1 (hne hw)).differentiableAt.differentiableWithinAt)
    (fun w hw => (hg w hw.1 (hne hw)).differentiableAt.differentiableWithinAt)
    fun w hw => (hf w hw.1 (hne hw)).deriv.trans (hg w hw.1 (hne hw)).deriv.symm
  have hm := ha (x := ⟨1 / 2, v.im⟩)
    ⟨show |(1 / 2 : ℝ)| < 1 by norm_num [abs_lt], mul_self_pos.2 hi⟩
  rw [h _ (by norm_num) (by norm_num), left_eq_add] at hm
  exact (ha ⟨hv, mul_self_pos.2 hi⟩).trans (by simp [hm])

/-- Off the real line, the logarithms of the sine `QuantumGroup.SixJAsymptotic.sinLog` and
`Published.SixJ.logSine` agree if the real part is between `-1` and `1`. -/
theorem sinLog_eq_logSine (hv : v ∈ unitStrip) (hi : v.im ≠ 0) : sinLog v = logSine v :=
  eq_of_hasDerivAt (fun w hw hi => hasDerivAt_sinLog hw (.inr hi))
    (fun w _ hi => (hasDerivAt_logSine hi).congr_deriv (by rw [cot_eq_cos_div_sin, mul_div_assoc]))
    (fun _ h0 h1 => (sinLog_eq h0 h1).trans (logSine_eq_log_sin h0 h1).symm) hv hi

/-- Off the real line, `QuantumGroup.SixJAsymptotic.sinPotential` is the log-sine integral
`Published.SixJ.logSineIntegral` if the real part is between `-1` and `1`. -/
theorem sinPotential_eq_of_im_ne_zero (hv : v ∈ unitStrip) (hi : v.im ≠ 0) :
    sinPotential v = logSineIntegral v :=
  eq_of_hasDerivAt (fun w hw hi => hasDerivAt_sinPotential hw (.inr hi))
    (fun w hw hi => by
      rw [sinLog_eq_logSine hw hi]
      exact hasDerivAt_logSineIntegral_of_im_ne_zero hi)
    (fun _ h0 h1 => sinPotential_eq h0 h1) hv hi

end Published.Links.LogSineIntegral
