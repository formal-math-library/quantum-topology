/-
The operator of the bigon times zero with a coupling has no kernel.
-/
import Canon.Lemmas.FloerTheory.ContactIndependenceTests.TwistedBigon.Disk

/-!
# The kernel of the coupled operator

In the frame of the bigon times zero the second coordinate sees the coefficient
`-π/2 tanh (π t / 2)`: multiplied by `1 / cosh² (π t / 2)` a solution there becomes one of the
bigon, so there is none.  A coupling with a positive pairing against the velocity therefore kills
the translation of the first coordinate.

## Main results

* `FloerTheory.ContactIndependence.TwistedBigon.eq_zero_of_modeOperator`: the second coordinate alone.
* `FloerTheory.ContactIndependence.TwistedBigon.eq_zero_of_operator_eq_zero`: the coupled operator.
-/

open Set Filter HeegaardFloer MeasureTheory
open FloerAnalysis FloerAnalysis.Orientation FloerAnalysis.CR
open scoped ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FloerTheory.ContactIndependence.TwistedBigon

/-- The velocity `1 / cosh (π t / 2)`. -/
def velocity (t : ℝ) : ℝ := (Real.cosh (π / 2 * t))⁻¹

theorem velocity_pos (t : ℝ) : 0 < velocity t := inv_pos.2 (Real.cosh_pos _)

theorem hasDerivAt_velocity (t : ℝ) : HasDerivAt velocity (-(bigonFun t * velocity t)) t :=
  hasDerivAt_inv_cosh t

theorem hasBoundedDeriv_velocity_sq :
    HasBoundedDeriv (fun p : ℝ × ℝ => velocity p.2 ^ 2) HeegaardFloer.strip := by
  have hd : (fun t => velocity t ^ 2) = fun t => 4 / π ^ 2 * deriv bigonFun t := funext fun t => by
    have h := (hasDerivAt_tanh_mul t).const_mul (π / 2)
    rw [show deriv bigonFun t = π / 2 * (π / 2 * (1 - Real.tanh (π / 2 * t) ^ 2)) from h.deriv,
      velocity, Real.tanh_eq_sinh_div_cosh]
    generalize π / 2 * t = x
    have := (Real.cosh_pos x).ne'
    have := Real.cosh_sq_sub_sinh_sq x
    field_simp
    linarith
  rw [show (fun p : ℝ × ℝ => velocity p.2 ^ 2) = fun p => (fun t => velocity t ^ 2) p.2 from rfl]
  refine hasBoundedDeriv_comp_snd (hd ▸ contDiff_const.mul
    (contDiff_infty_iff_deriv.1 contDiff_bigonFun).2) fun i => ?_
  obtain ⟨C, hC⟩ := bigonCoefficient.bounded (i + 1)
  refine ⟨4 / π ^ 2 * C, fun t => ?_⟩
  rw [hd, iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (by positivity : 0 < 4 / π ^ 2),
    ← iteratedDeriv_succ']
  exact mul_le_mul_of_nonneg_left (hC t) (by positivity)

theorem one_add_abs_le_two_mul_cosh (x : ℝ) : 1 + |x| ≤ 2 * Real.cosh x := by
  rw [← Real.cosh_abs x, Real.cosh_eq]
  linarith [Real.add_one_le_exp |x|, Real.exp_pos (-|x|)]

theorem tendsto_velocity : Tendsto velocity atTop (𝓝 0) ∧ Tendsto velocity atBot (𝓝 0) := by
  have h : ∀ t, velocity t ≤ 2 * (1 + |π / 2 * t|)⁻¹ := fun t => by
    rw [velocity, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (Real.cosh_pos _) (by positivity)]
    linarith [one_add_abs_le_two_mul_cosh (π / 2 * t)]
  have key : ∀ l : Filter ℝ, Tendsto (fun t => |π / 2 * t|) l atTop → Tendsto velocity l (𝓝 0) :=
    fun l hl => squeeze_zero (fun t => (velocity_pos t).le) h (by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left l 1 hl)).const_mul 2)
  exact ⟨key _ (tendsto_abs_atTop_atTop.comp (tendsto_id.const_mul_atTop Real.pi_div_two_pos)),
    key _ (tendsto_abs_atBot_atTop.comp (tendsto_id.const_mul_atBot Real.pi_div_two_pos))⟩

/-- A decaying solution for the coefficient `-π/2 tanh (π t / 2)` vanishes. -/
theorem eq_zero_of_modeOperator {f : ℝ × ℝ → ℂ} (hf : IsRapid f)
    (hf0 : ∀ t, (f (0, t)).im = 0 ∧ (f (1, t)).im = 0)
    (heq : EqOn (modeOperator (fun t => -bigonFun t) f) 0 HeegaardFloer.strip) :
    EqOn f 0 HeegaardFloer.strip := by
  set g : ℝ × ℝ → ℂ := fun p => ((velocity p.2 ^ 2 : ℝ) : ℂ) * f p
  have hg : IsRapid g := hf.ofReal_mul hasBoundedDeriv_velocity_sq
  have hg0 : ∀ t, (g (0, t)).im = 0 ∧ (g (1, t)).im = 0 := fun t => by simp [g, hf0 t, sq]
  have hgeq : EqOn (modeOperator bigonCoefficient.toFun g) 0 HeegaardFloer.strip := fun p hp => by
    have h1 := ((hasDerivAt_velocity p.2).fun_pow 2).ofReal_comp.hasFDerivAt.comp p
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have h2 := (h1.hasFDerivWithinAt.mul
      (hf.differentiableOn p hp).hasFDerivWithinAt).fderivWithin (uniqueDiffOn_strip p hp)
    have e : modeOperator bigonCoefficient.toFun g p =
        ((velocity p.2 ^ 2 : ℝ) : ℂ) * modeOperator (fun t => -bigonFun t) f p := by
      simp only [modeOperator, dsWithin, dtWithin]
      rw [show fderivWithin ℝ g HeegaardFloer.strip p = _ from h2]
      simp [bigonCoefficient, g]
      ring
    rw [e, heq hp]
    simp
  obtain ⟨c, hc, -, hcg⟩ := bigonCoefficient.exists_eq_zeroMode hg hg0 hgeq
  obtain ⟨δ, hδ, C, hC0, hC⟩ := hf.exists_bound
  have hf' : ∀ p ∈ HeegaardFloer.strip, f p = ((c 0 * Real.cosh (π / 2 * p.2) : ℝ) : ℂ) :=
    fun p hp => by
      have h : ((velocity p.2 ^ 2 : ℝ) : ℂ) * f p = ((c 0 * velocity p.2 : ℝ) : ℂ) := by
        rw [velocity, ← bigonCoefficient_eq_mul hc p.2]
        exact hcg hp
      have hv : ((velocity p.2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (velocity_pos p.2).ne'
      rw [show Real.cosh (π / 2 * p.2) = (velocity p.2)⁻¹ by rw [velocity, inv_inv]]
      push_cast at h ⊢
      field_simp at h ⊢
      linear_combination h
  have hc0 : c 0 = 0 := by
    by_contra hne
    set T := 2 * (C / |c 0| + 1) / (π / 2)
    have hT := hC (0, T) (mem_strip ⟨le_rfl, zero_le_one⟩)
    rw [hf' _ (mem_strip ⟨le_rfl, zero_le_one⟩), Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.cosh_pos _)] at hT
    have h1 : |c 0| * Real.cosh (π / 2 * T) ≤ C :=
      hT.trans (mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.2 (by
        nlinarith [abs_nonneg T])))
    have h2 : π / 2 * T = 2 * (C / |c 0| + 1) := by
      simp only [T]
      field_simp
    have h3 := one_add_abs_le_two_mul_cosh (π / 2 * T)
    rw [h2, abs_of_pos (by positivity)] at h3
    rw [h2] at h1
    have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (c 0))
    have h5 : |c 0| * (C / |c 0|) = C := mul_div_cancel₀ _ (abs_pos.2 hne).ne'
    nlinarith [abs_pos.2 hne]
  intro p hp
  simp [hf' p hp, hc0]

/-- A coupling of the velocity with a nonnegative right-hand side that is positive somewhere on
the middle line is no value of the operator with the coefficient `-π/2 tanh (π t / 2)`. -/
theorem eq_zero_of_coupled {f : ℝ × ℝ → ℂ} (hf : IsRapid f)
    (hf0 : ∀ t, (f (0, t)).im = 0 ∧ (f (1, t)).im = 0) {Q : ℝ × ℝ → ℝ}
    (hQc : ContinuousOn Q HeegaardFloer.strip) (hQ : ∀ p ∈ HeegaardFloer.strip, 0 ≤ Q p)
    (hQ0 : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < Q (s, 0)) {l : ℝ}
    (heq : ∀ p ∈ HeegaardFloer.strip,
      modeOperator (fun t => -bigonFun t) f p = ((-(l * Q p) : ℝ) : ℂ)) : l = 0 := by
  have hslice : ∀ t, ContinuousOn (fun s => Q (s, t)) (Icc 0 1) := fun t =>
    hQc.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => mem_strip hs
  set q : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..1, Q (s, t)
  have hq : ∀ t, 0 ≤ q t := fun t =>
    intervalIntegral.integral_nonneg zero_le_one fun s hs => hQ _ (mem_strip hs)
  have hode : ∀ t, HasDerivAt (coeffAt 0 f) (bigonFun t * coeffAt 0 f t - l * q t) t := fun t => by
    refine (hasDerivAt_coeffAt hf 0 t).congr_deriv ?_
    have hs := fun {g : ℝ × ℝ → ℂ} (hg : ContinuousOn g HeegaardFloer.strip) =>
      continuousOn_slice hg t
    have e2 : modeCoeff 0 (fun s => dtWithin f (s, t)) = modeCoeff 0 (fun s =>
        (fun x => ((bigonFun t : ℂ) * f (x, t) + ((-(l * Q (x, t)) : ℝ) : ℂ))) s -
          -Complex.I * dsWithin f (s, t)) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le zero_le_one] at hs
      refine congrArg (fun z : ℂ => (z * conj (stripMode 0 s)).re) ?_
      have := heq (s, t) (mem_strip hs)
      simp only [modeOperator] at this
      push_cast at this ⊢
      linear_combination this
    show modeCoeff 0 (fun s => dtWithin f (s, t)) = _
    rw [e2, modeCoeff_sub (u := fun x => (bigonFun t : ℂ) * f (x, t) + ((-(l * Q (x, t)) : ℝ) : ℂ))
        (v := fun x => -Complex.I * dsWithin f (x, t))
        ((continuousOn_const.mul (hs hf.continuousOn)).add
          (Complex.continuous_ofReal.comp_continuousOn (((hslice t).const_mul l).neg)))
        (continuousOn_const.mul (hs hf.dsWithin.continuousOn)) 0,
      modeCoeff_ds (hs hf.continuousOn) (hs hf.dsWithin.continuousOn)
        (fun s hs => hasDerivWithinAt_across hf.differentiableOn hs t) (hf0 t).1 (hf0 t).2]
    have hr : ContinuousOn (fun s => (f (s, t) * conj (stripMode 0 s)).re) (Icc 0 1) :=
      Complex.continuous_re.comp_continuousOn ((hs hf.continuousOn).mul
        (Complex.continuous_conj.comp (continuous_stripMode 0)).continuousOn)
    simp only [coeffAt, modeCoeff, q]
    simp only [stripMode, Int.cast_zero, mul_zero, zero_mul, Complex.ofReal_zero,
      Complex.exp_zero, map_one, mul_one, sub_zero, Complex.add_re, Complex.re_ofReal_mul,
      Complex.ofReal_re]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    · ring
    · exact (continuousOn_const.mul (by simpa [stripMode] using hr)).intervalIntegrable_of_Icc
        zero_le_one
    · exact (((hslice t).const_mul l).neg).intervalIntegrable_of_Icc zero_le_one
  set y : ℝ → ℝ := fun t => l * (coeffAt 0 f t * velocity t)
  have hy : ∀ t, HasDerivAt y (-(l ^ 2 * (q t * velocity t))) t := fun t =>
    (((hode t).mul (hasDerivAt_velocity t)).const_mul l).congr_deriv (by ring)
  have hanti : Antitone y := antitone_of_deriv_nonpos (fun t => (hy t).differentiableAt) fun t => by
    rw [(hy t).deriv]
    have := mul_nonneg (sq_nonneg l) (mul_nonneg (hq t) (velocity_pos t).le)
    linarith
  obtain ⟨δ, hδ, C, hC0, hC⟩ := hf.exists_bound
  have hb : ∀ t, ‖y t‖ ≤ |l| * C * velocity t := fun t => by
    have h : |coeffAt 0 f t| ≤ C := abs_modeCoeff_le_sup (fun s hs => (hC _ (mem_strip hs)).trans
      (mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])))) 0
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (velocity_pos t), mul_assoc |l|]
    gcongr
    exact (velocity_pos t).le
  have hlim : ∀ F : Filter ℝ, Tendsto velocity F (𝓝 0) → Tendsto y F (𝓝 0) := fun F hF =>
    squeeze_zero_norm hb (by simpa using hF.const_mul (|l| * C))
  have hy0 : ∀ t, y t = 0 := fun t => le_antisymm
    (ge_of_tendsto (hlim _ tendsto_velocity.2) (eventually_le_atBot t |>.mono fun u hu => hanti hu))
    (le_of_tendsto (hlim _ tendsto_velocity.1) (eventually_ge_atTop t |>.mono fun u hu => hanti hu))
  have h0 : -(l ^ 2 * (q 0 * velocity 0)) = 0 := by
    refine (hy 0).unique ?_
    rw [show y = fun _ => 0 from funext hy0]
    exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hq0 : 0 < q 0 := intervalIntegral.intervalIntegral_pos_of_pos_on
    ((hslice 0).intervalIntegrable_of_Icc zero_le_one) hQ0 zero_lt_one
  have := mul_pos hq0 (velocity_pos 0)
  rcases mul_eq_zero.1 (neg_eq_zero.1 h0) with h | h
  · exact pow_eq_zero_iff two_ne_zero |>.1 h
  · linarith

/-- A coordinate of a decaying section is a rapid function. -/
theorem isRapid_coordinate {f : ℝ × ℝ → Fin 2 → ℂ} (hf : f ∈ stripTargets 2) (k : Fin 2) :
    IsRapid fun p => f p k :=
  fun m => ((mem_stripTargets_iff.1 hf).2 m).clm_comp (ContinuousLinearMap.proj k)

/-- **No kernel.**  With a coupling `γ` that is nonnegative and positive on the middle line the
operator of the representative for the standard structure has no kernel, if the real part of the
frame of the bigon is nonnegative, and positive on the middle line. -/
theorem eq_zero_of_operator_eq_zero {γ : ℝ × ℝ → ℝ}
    (hγc : ContinuousOn γ HeegaardFloer.strip) (hγ : ∀ p ∈ HeegaardFloer.strip, 0 ≤ γ p)
    (hγ0 : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < γ (s, 0))
    (hF : ∀ p ∈ HeegaardFloer.strip, 0 ≤ (bigonFrame p).re)
    (hF0 : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (bigonFrame (s, 0)).re)
    {ξ : ℝ × ℝ → Fin 2 → ℂ} (hξ : ξ ∈ stripSections 2)
    (h0 : modelOperator (potentialWith γ) ξ = 0) : ξ = 0 := by
  have hrap := fun k => isRapid_coordinate hξ.1 k
  have hreal : ∀ k t, (ξ (0, t) k).im = 0 ∧ (ξ (1, t) k).im = 0 := fun k t =>
    ⟨(hξ.2 t).1 k, (hξ.2 t).2 k⟩
  have hrow : ∀ p ∈ HeegaardFloer.strip, ∀ k, dsWithin (fun q => ξ q k) p +
      Complex.I * dtWithin (fun q => ξ q k) p + potentialWith γ p (ξ p) k = 0 := fun p hp k => by
    have hd : ∀ v, fderivWithin ℝ (fun q => ξ q k) HeegaardFloer.strip p v =
        fderivWithin ℝ ξ HeegaardFloer.strip p v k := fun v => by
      rw [((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) k).hasFDerivAt
        |>.comp_hasFDerivWithinAt p (hξ.1.2.1.differentiableOn (by simp) p hp).hasFDerivWithinAt
        ).fderivWithin (uniqueDiffOn_strip p hp) |> fun e =>
          (e : fderivWithin ℝ (fun q => ξ q k) HeegaardFloer.strip p = _)]
      rfl
    have h := congrFun (congrFun h0 p) k
    simp only [modelOperator, fieldOperator_apply _ _ ξ hp] at h
    simp only [dsWithin, dtWithin, hd]
    simpa [Gauge.mulI] using h
  have h1 : EqOn (modeOperator bigonCoefficient.toFun fun q => ξ q 0) 0 HeegaardFloer.strip :=
    fun p hp => by
      have h := hrow p hp 0
      simp only [potentialWith, add_apply, smul_apply, Pi.add_apply, Pi.smul_apply, coupling_zero,
        smul_zero, add_zero, mulPair_apply, diagonalPair, Matrix.cons_val_zero] at h
      simp only [modeOperator, bigonCoefficient, Pi.zero_apply]
      linear_combination -Complex.I * h + (dtWithin (fun q => ξ q 0) p + bigonFun p.2 * ξ p 0) *
        Complex.I_mul_I
  obtain ⟨c, hc, -, hξ0⟩ := bigonCoefficient.exists_eq_zeroMode (hrap 0) (hreal 0) h1
  have hξv : ∀ p ∈ HeegaardFloer.strip, ξ p 0 = ((c 0 * velocity p.2 : ℝ) : ℂ) := fun p hp => by
    rw [velocity, ← bigonCoefficient_eq_mul hc p.2]
    exact hξ0 hp
  have h2 : ∀ p ∈ HeegaardFloer.strip, modeOperator (fun t => -bigonFun t) (fun q => ξ q 1) p =
      ((-(c 0 * (γ p * velocity p.2 * (bigonFrame p).re)) : ℝ) : ℂ) := fun p hp => by
    have h := hrow p hp 1
    simp only [potentialWith, add_apply, smul_apply, Pi.add_apply, Pi.smul_apply, coupling_one,
      mulPair_apply, diagonalPair, Matrix.cons_val_one, Complex.real_smul, hξv p hp,
      Complex.re_mul_ofReal] at h
    simp only [modeOperator]
    push_cast at h ⊢
    linear_combination -Complex.I * h + (dtWithin (fun q => ξ q 1) p - bigonFun p.2 * ξ p 1 +
      (γ p : ℂ) * ((bigonFrame p).re * ((c 0 : ℂ) * velocity p.2))) * Complex.I_mul_I
  have hv : Continuous velocity :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_velocity t).continuousAt
  have hc0 : c 0 = 0 := eq_zero_of_coupled (hrap 1) (hreal 1)
    ((hγc.mul (hv.comp continuous_snd).continuousOn).mul
      (Complex.continuous_re.comp_continuousOn contDiffOn_bigonFrame.continuousOn))
    (fun p hp => mul_nonneg (mul_nonneg (hγ p hp) (velocity_pos _).le) (hF p hp))
    (fun s hs => mul_pos (mul_pos (hγ0 s hs) (velocity_pos _)) (hF0 s hs)) h2
  have h3 := eq_zero_of_modeOperator (hrap 1) (hreal 1) fun p hp => by
    rw [h2 p hp, hc0]
    simp
  funext p k
  by_cases hp : p ∈ HeegaardFloer.strip
  · fin_cases k
    · simp [hξv p hp, hc0]
    · exact h3 hp
  · rw [hξ.1.1 p hp]
    rfl

end FloerTheory.ContactIndependence.TwistedBigon
