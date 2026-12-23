import Canon.Lemmas.Links.Proofs.SixJ.LogSineIntegral

/-!
# The phase function of Racah's sum

`Published.SixJ.phaseFunction τ κ` is the phase function of Racah's sum for four lower bounds `τ`
and four upper bounds `κ`. `QuantumGroup.SixJAsymptotic.MarkConfig.phase` is the phase function for
bounds at mutual distances less than `1`, written with another formula for the log-sine integral.
The two agree at every point whose distances from the bounds have real parts between `-1` and `1`.

## Main results

* `Published.Links.PhaseFunction.sinPotential_eq`: the two formulas for the log-sine integral.
* `Published.Links.PhaseFunction.phase_eq`: the two phase functions are equal.
-/

open Complex MeasureTheory Set

open scoped Real

namespace Published.Links.PhaseFunction

open QuantumGroup.SixJAsymptotic Published.SixJ

variable {x : ℝ}

/-- Between `0` and `1` the logarithm of the sine is real. -/
theorem logSine_ofReal (h0 : 0 < x) (h1 : x < 1) :
    logSine x = Real.log (Real.sin (π * x)) := by
  rw [logSine_eq_log_sin (by simpa) (by simpa), ← ofReal_mul, ← ofReal_sin, ← ofReal_log]
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).le

/-- The logarithm of the sine at a negative real number. -/
theorem logSine_neg_ofReal (h0 : 0 < x) (h1 : x < 1) : logSine (-x) = logSine x + π * I := by
  have hr : (starRingEnd ℂ) (logSine x) = logSine x := by rw [logSine_ofReal h0 h1, conj_ofReal]
  have hs : 0 < (1 - exp (2 * π * I * x)).re := by
    have h : 2 * π * I * x = (2 * (π * x) : ℝ) * I := by
      push_cast
      ring
    rw [h, sub_re, exp_ofReal_mul_I_re, one_re, Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq (π * x),
      Real.sin_pos_of_pos_of_lt_pi (x := π * x) (by positivity) (by nlinarith [Real.pi_pos])]
  have hc : log (1 - exp (2 * π * I * -x)) = (starRingEnd ℂ) (log (1 - exp (2 * π * I * x))) := by
    rw [← log_conj _ (slitPlane_arg_ne_pi (.inl hs)), map_sub, ← exp_conj]
    simp [map_ofNat]
  simp only [logSine, neg_im, ofReal_im, neg_zero, le_refl, if_true, map_sub, map_mul, conj_ofReal,
    conj_I, map_div₀, map_one, map_ofNat] at hr ⊢
  rw [hc]
  linear_combination hr

/-- The log-sine integral `Published.SixJ.logSineIntegral` at a negative real number. -/
theorem logSineIntegral_neg_ofReal (h0 : 0 < x) (h1 : x < 1) :
    logSineIntegral (-x) = -logSineIntegral x - π * I * x := by
  have hx {t : ℝ} (ht : t ∈ uIoc 0 1) : 0 < t * x ∧ t * x < 1 := by
    rw [uIoc_of_le zero_le_one] at ht
    exact ⟨mul_pos ht.1 h0, (mul_le_of_le_one_left h0.le ht.2).trans_lt h1⟩
  have hi : IntervalIntegrable (fun t : ℝ => logSine (t * x)) volume 0 1 := by
    have h := (intervalIntegrable_log_sin (a := 0) (b := π * x)).comp_mul_left (c := π * x)
    rw [zero_div, div_self (by positivity)] at h
    refine IntervalIntegrable.congr (fun t ht => ?_)
      (f := fun t => ((Real.log (Real.sin (π * x * t)) : ℝ) : ℂ)) ⟨h.1.ofReal, h.2.ofReal⟩
    rw [← ofReal_mul, logSine_ofReal (hx ht).1 (hx ht).2, mul_comm t, ← mul_assoc]
  have h : ∫ t in (0 : ℝ)..1, logSine (t * -x) = (∫ t in (0 : ℝ)..1, logSine (t * x)) + π * I := by
    rw [intervalIntegral.integral_congr_ae (g := fun t : ℝ => logSine (t * x) + π * I)
      (.of_forall fun t ht => ?_), intervalIntegral.integral_add hi (by simp)]
    · simp
    · rw [mul_neg, ← ofReal_mul, logSine_neg_ofReal (hx ht).1 (hx ht).2]
  rw [logSineIntegral, logSineIntegral, h]
  ring

/-- The function `QuantumGroup.SixJAsymptotic.sinPotential` at a negative real number. -/
theorem sinPotential_neg_ofReal (h0 : 0 < x) : sinPotential (-x) = -sinPotential x - π * I * x := by
  rw [sinPotential, sinPotential, sincPrim_neg, Complex.log, Complex.log, norm_neg, ← ofReal_neg,
    arg_ofReal_of_neg (neg_lt_zero.2 h0), arg_ofReal_of_nonneg h0.le]
  push_cast
  ring

/-- If the real part of `v` is between `-1` and `1`, the value of
`QuantumGroup.SixJAsymptotic.sinPotential` at `v` is the log-sine integral
`Published.SixJ.logSineIntegral`. -/
theorem sinPotential_eq {v : ℂ} (hv : v ∈ unitStrip) : sinPotential v = logSineIntegral v := by
  by_cases h : v.im = 0
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = v := ⟨v.re, Complex.ext rfl h.symm⟩
    obtain ⟨h1, h2⟩ : -1 < x ∧ x < 1 := abs_lt.1 hv
    rcases lt_trichotomy 0 x with hx | rfl | hx
    · exact LogSineIntegral.sinPotential_eq (by simpa) (by simpa)
    · simp [sinPotential, sincPrim, sinPrimTerm, logSineIntegral]
    · obtain ⟨y, rfl⟩ : ∃ y, x = -y := ⟨-x, (neg_neg x).symm⟩
      rw [neg_lt_zero] at hx
      have hy : y < 1 := neg_lt_neg_iff.1 h1
      rw [ofReal_neg, sinPotential_neg_ofReal hx, logSineIntegral_neg_ofReal hx hy,
        LogSineIntegral.sinPotential_eq (by simpa) (by simpa)]
  · exact LogSineIntegral.sinPotential_eq_of_im_ne_zero hv h

/-- **The two phase functions agree.** At every point of its domain, the phase
`QuantumGroup.SixJAsymptotic.MarkConfig.phase` of four lower bounds `τ` and four upper bounds `κ` is
the phase function `Published.SixJ.phaseFunction` of these bounds. -/
theorem phase_eq (C : MarkConfig) {w : ℂ} (hw : w ∈ C.domain) :
    C.phase w = phaseFunction C.τ C.κ w := by
  have h₁ (a : Fin 4) : sinPotential (w - C.τ a) = logSineIntegral (w - C.τ a) :=
    sinPotential_eq (by simpa [unitStrip] using (hw a).1)
  have h₂ (a : Fin 4) : sinPotential (C.κ a - w) = logSineIntegral (C.κ a - w) :=
    sinPotential_eq (by simpa [unitStrip] using (hw a).2)
  simp only [MarkConfig.phase, phaseFunction, h₁, h₂]

end Published.Links.PhaseFunction
