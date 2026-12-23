/-
Watson's lemma for Borel sums in a sector.
-/
import Canon.Lemmas.GukovManolescu.BorelProduct
import Canon.Lemmas.KnotResurgence.HalfPlaneJump.SectorSum

/-!
# The asymptotic expansion of Borel sums in a sector

The Borel sums of a formal power series in one direction have that series as their asymptotic
expansion, uniformly in every sector of less than a half turn around this direction.  The Laplace
integrals need not converge absolutely.

## Main results

* `PowerSeries.isBigO_sub_sum_of_hasBorelSumAlong`: Watson's lemma in a sector.
-/

open Complex Filter MeasureTheory Set Asymptotics
open scoped Real Topology Nat

namespace PowerSeries

/-- A Laplace integral of a function of order `N` at `0` is of order `N + 1` in `1 / w`, uniformly
in a half-plane. -/
theorem exists_norm_le_of_tendsto_integral {h : ℝ → ℂ} (hc : ContinuousOn h (Ici 0)) {N : ℕ}
    {C r : ℝ} (hr : 0 < r) (hh : ∀ t ∈ Icc 0 r, ‖h t‖ ≤ C * t ^ N) {w₀ s₀ : ℂ}
    (h₀ : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, cexp (-(t * w₀)) * h t) atTop (𝓝 s₀)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w s : ℂ, 0 < (w - w₀).re →
      Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, cexp (-(t * w)) * h t) atTop (𝓝 s) →
      ‖s‖ ≤ K * (‖w - w₀‖ / (w - w₀).re ^ (N + 2)) := by
  set k : ℝ → ℂ := fun t => cexp (-(max t 0 * w₀)) * h (max t 0) with hk
  have hkc : Continuous k := by
    have h1 : ContinuousOn (fun t : ℝ => cexp (-(t * w₀)) * h t) (Ici 0) :=
      ContinuousOn.mul (by fun_prop) hc
    exact h1.comp_continuous (f := fun t : ℝ => max t 0) (continuous_id.max continuous_const)
      fun t => mem_Ici.2 (le_max_right t 0)
  have hk0 {t : ℝ} (ht : 0 ≤ t) : k t = cexp (-(t * w₀)) * h t := by simp only [hk, max_eq_left ht]
  set W : ℝ → ℂ := fun u => ∫ t in (0 : ℝ)..u, k t with hW
  have hWc : Continuous W := intervalIntegral.continuous_primitive
    (fun _ _ => hkc.intervalIntegrable _ _) 0
  have hWs : Tendsto W atTop (𝓝 s₀) := h₀.congr' ((eventually_ge_atTop 0).mono fun R hR =>
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le hR] at ht
      exact (hk0 ht.1).symm)
  -- the primitive is of order `N + 1`
  obtain ⟨K, hK⟩ : ∃ K, ∀ u, 0 ≤ u → ‖W u‖ ≤ K * u ^ (N + 1) := by
    obtain ⟨M, hM⟩ : ∃ M, ∀ u, 0 ≤ u → ‖W u‖ ≤ M := by
      obtain ⟨X, hX⟩ := eventually_atTop.1 (hWs.norm.eventually_le_const (lt_add_one ‖s₀‖))
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := X)).exists_bound_of_continuousOn
        hWc.continuousOn
      refine ⟨max C (‖s₀‖ + 1), fun x hx => ?_⟩
      rcases le_total x X with h | h
      · exact (hC x ⟨hx, h⟩).trans (le_max_left _ _)
      · exact (hX x h).trans (le_max_right _ _)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
    have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hh r ⟨hr.le, le_rfl⟩))
      (pow_pos hr N)
    refine ⟨Real.exp (‖w₀‖ * r) * C + M / r ^ (N + 1), fun u hu => ?_⟩
    rcases le_total u r with hur | hur
    · have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (f := k) (a := 0) (b := u)
        (C := Real.exp (‖w₀‖ * r) * (C * u ^ N)) fun t ht => by
          rw [uIoc_of_le hu] at ht
          rw [hk0 ht.1.le, norm_mul, norm_exp]
          refine mul_le_mul (Real.exp_le_exp.2 ?_) ((hh t ⟨ht.1.le, ht.2.trans hur⟩).trans ?_)
            (norm_nonneg _) (Real.exp_pos _).le
          · refine (le_abs_self _).trans ((abs_re_le_norm _).trans ?_)
            rw [norm_neg, norm_mul, norm_real, Real.norm_of_nonneg ht.1.le, mul_comm]
            exact mul_le_mul_of_nonneg_left (ht.2.trans hur) (norm_nonneg _)
          · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 N) hC0
      rw [sub_zero, abs_of_nonneg hu] at h1
      refine h1.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (by positivity)))
      ring
    · refine (hM u hu).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (by positivity)))
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      gcongr
  have hK0 : 0 ≤ K := by simpa using (norm_nonneg _).trans (hK 1 zero_le_one)
  refine ⟨K * (N + 1)!, by positivity, fun w s hw hs => ?_⟩
  set c : ℂ := w - w₀ with hcdef
  -- integration by parts
  have hparts (R : ℝ) (hR : 0 ≤ R) : ∫ t in (0 : ℝ)..R, cexp (-(t * w)) * h t =
      cexp (-(R * c)) * W R + c * ∫ t in (0 : ℝ)..R, cexp (-(t * c)) * W t := by
    have hd (u : ℝ) : HasDerivAt (fun u : ℝ => cexp (-(u * c)) * W u)
        (-c * (cexp (-(u * c)) * W u) + cexp (-(u * c)) * k u) u := by
      have h1 : HasDerivAt (fun u : ℝ => cexp (-(u * c))) (cexp (-(u * c)) * (-(1 * c))) u :=
        (((hasDerivAt_id' u).ofReal_comp.mul_const c).fun_neg).cexp
      have h2 : HasDerivAt W (k u) u :=
        intervalIntegral.integral_hasDerivAt_right (hkc.intervalIntegrable _ _)
          (hkc.stronglyMeasurableAtFilter _ _) hkc.continuousAt
      refine (h1.mul h2).congr_deriv ?_
      ring
    have h0 : W 0 = 0 := intervalIntegral.integral_same
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R)
      (fun u _ => hd u) ((by fun_prop : Continuous _).intervalIntegrable _ _)
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, h0, mul_zero, sub_zero] at h1
    have h2 : ∫ t in (0 : ℝ)..R, cexp (-(t * w)) * h t = ∫ t in (0 : ℝ)..R, cexp (-(t * c)) * k t :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le hR] at ht
        simp only [hk0 ht.1, ← mul_assoc, ← Complex.exp_add, hcdef]
        congr 2
        ring
    rw [h2, ← h1]
    ring
  have hexp (t : ℝ) : ‖cexp (-(t * c))‖ = Real.exp (-(t * c.re)) := by
    rw [norm_exp, neg_re, re_ofReal_mul]
  have hint : ∫ t in Ioi (0 : ℝ), t ^ (N + 1) * Real.exp (-(t * c.re)) =
      (N + 1)! / c.re ^ (N + 2) := by
    have h3 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ((N + 1 : ℕ) : ℝ) + 1)
      (by positivity) hw
    rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right] at h3
    simp only [Real.rpow_natCast, mul_comm c.re] at h3
    rw [h3, ← Nat.cast_succ, Real.rpow_natCast, one_div, inv_pow, div_eq_inv_mul]
  have hintb : IntegrableOn (fun t : ℝ => K * (t ^ (N + 1) * Real.exp (-(t * c.re)))) (Ioi 0) :=
    (LogLaplace.integrableOn_pow_mul_exp (N + 1) hw).const_mul K
  have hle (R : ℝ) (hR : 0 ≤ R) : ‖∫ t in (0 : ℝ)..R, cexp (-(t * w)) * h t‖ ≤
      Real.exp (-(R * c.re)) * ‖W R‖ + ‖c‖ * (K * ((N + 1)! / c.re ^ (N + 2))) := by
    rw [hparts R hR, ← hexp, ← norm_mul]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_mul, intervalIntegral.integral_of_le hR, ← hint, ← integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_integral_le_of_norm_le (hintb.mono_set Ioc_subset_Ioi_self)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)).trans
      (setIntegral_mono_set hintb ((ae_restrict_mem measurableSet_Ioi).mono
        fun t ht => ?_) Ioc_subset_Ioi_self.eventuallyLE)
    · rw [norm_mul, hexp, ← mul_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_right (hK t ht.1.le) (Real.exp_pos _).le
    · have := mem_Ioi.1 ht
      exact mul_nonneg hK0 (by positivity)
  have h1 : Tendsto (fun R : ℝ => Real.exp (-(R * c.re)) * ‖W R‖ +
      ‖c‖ * (K * ((N + 1)! / c.re ^ (N + 2)))) atTop
      (𝓝 (0 * ‖s₀‖ + ‖c‖ * (K * ((N + 1)! / c.re ^ (N + 2))))) :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hw)).mul
      hWs.norm).add_const _
  refine (le_of_tendsto_of_tendsto hs.norm h1 ((eventually_ge_atTop 0).mono hle)).trans
    (le_of_eq ?_)
  ring

variable {f : PowerSeries ℂ} {α : ℝ}

/-- The Borel sum in the direction `α` as a Laplace integral over the ray of `α`. -/
theorem HasBorelSumAlong.exists_ray {τ s : ℂ} (hτ : τ ≠ 0)
    (h : HasBorelSumAlong f τ (α - τ.arg) s) :
    ∃ g : ℂ → ℂ, HasFPowerSeriesAt g (borelSeries f) 0 ∧
      (∀ t : ℝ, 0 ≤ t → AnalyticAt ℂ g (t * Circle.exp α)) ∧
      Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, cexp (-(t * (Circle.exp α / τ))) *
        g (t * Circle.exp α)) atTop (𝓝 (τ / Circle.exp α * s)) := by
  obtain ⟨g, hg, ha, hs⟩ := h
  have hτ' : 0 < ‖τ‖ := norm_pos_iff.2 hτ
  have hdir (t : ℝ) :
      (t * Circle.exp (α - τ.arg) * τ : ℂ) = ((t * ‖τ‖ : ℝ) : ℂ) * Circle.exp α := by
    rw [mul_assoc, LogLaplace.circle_sub_arg_mul]
    push_cast
    ring
  have hu : (Circle.exp (α - τ.arg) : ℂ) = ‖τ‖ * (Circle.exp α / τ) := by
    rw [← mul_div_assoc, ← LogLaplace.circle_sub_arg_mul, mul_div_cancel_right₀ _ hτ]
  refine ⟨g, hg, fun t ht => ?_, ?_⟩
  · have h1 := ha (t / ‖τ‖) (by positivity)
    rwa [hdir, div_mul_cancel₀ _ hτ'.ne'] at h1
  · refine ((hs.comp (tendsto_id.atTop_div_const hτ')).const_mul
      (τ / Circle.exp α)).congr fun R => ?_
    have h1 := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := R / ‖τ‖)
      (fun t : ℝ => cexp (-(t * (Circle.exp α / τ))) * g (t * Circle.exp α)) ‖τ‖
    rw [zero_mul, div_mul_cancel₀ _ hτ'.ne'] at h1
    rw [← h1, real_smul]
    simp only [Function.comp_apply, id]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h2 : (t : ℂ) * Circle.exp (α - τ.arg) = ((t * ‖τ‖ : ℝ) : ℂ) * (Circle.exp α / τ) := by
      rw [hu]
      push_cast
      ring
    have h3 : (Circle.exp α : ℂ) ≠ 0 := Circle.coe_ne_zero _
    simp only [h2]
    rw [hu]
    field_simp

/-- Two continuations along a ray agree on it. -/
theorem eq_of_hasFPowerSeriesAt_ray {g g' : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {v : ℂ}
    (hg : HasFPowerSeriesAt g p 0) (hg' : HasFPowerSeriesAt g' p 0)
    (ha : ∀ t : ℝ, 0 ≤ t → AnalyticAt ℂ g (t * v)) (ha' : ∀ t : ℝ, 0 ≤ t → AnalyticAt ℂ g' (t * v))
    {t : ℝ} (ht : 0 ≤ t) : g (t * v) = g' (t * v) := by
  have hP : IsPreconnected ((fun t : ℝ => (t : ℂ) * v) '' Ici 0) :=
    isPreconnected_Ici.image _ (by fun_prop : Continuous fun t : ℝ => (t : ℂ) * v).continuousOn
  have he : g =ᶠ[𝓝 0] g' := by
    filter_upwards [hg.eventually_hasSum, hg'.eventually_hasSum] with z hz hz'
    simpa using hz.unique hz'
  have h1 : AnalyticOnNhd ℂ g ((fun t : ℝ => (t : ℂ) * v) '' Ici 0) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ha t ht
  have h2 : AnalyticOnNhd ℂ g' ((fun t : ℝ => (t : ℂ) * v) '' Ici 0) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ha' t ht
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 hP ⟨0, Set.self_mem_Ici, by simp⟩ he ⟨t, ht, rfl⟩

/-- **Watson's lemma in a sector.**  The Borel sums in one direction have the series as their
asymptotic expansion, uniformly in the directions of a smaller angle. -/
theorem isBigO_sub_sum_of_hasBorelSumAlong {X : Type*} {l : Filter X} {τ B : X → ℂ} {η : ℝ}
    (hη : 0 < η) (hτ : Tendsto τ l (𝓝[≠] 0))
    (hα : ∀ᶠ x in l, η * ‖τ x‖ ≤ (τ x * Circle.exp (-α)).re)
    (hB : ∀ᶠ x in l, HasBorelSumAlong f (τ x) (α - (τ x).arg) (B x)) (N : ℕ) :
    (fun x => B x - ∑ k ∈ Finset.range N, coeff k f * τ x ^ k) =O[l] fun x => τ x ^ N := by
  rcases l.eq_or_neBot with rfl | _
  · exact IsBigO.of_bound 0 eventually_bot
  have hτ0 : ∀ᶠ x in l, τ x ≠ 0 := hτ self_mem_nhdsWithin
  -- the terms of order less than `N` are taken away
  set a : ℕ → ℂ := fun k => if k < N then -coeff k f else 0 with ha
  have hP (σ : ℂ) {θ : ℝ} (hθ : 0 < Real.cos θ) : HasBorelSumAlong (PowerSeries.mk a) σ θ
      (-∑ k ∈ Finset.range N, coeff k f * σ ^ k) := by
    have hr : 0 < (‖σ‖ + 1) / Real.cos θ := div_pos (by positivity) hθ
    have h1 := FurtherNotions.BorelRay.hasBorelSumAlong_of_le (a := a) (θ := θ) (τ := σ) hr
      (C := ∑ k ∈ Finset.range N, ‖a k‖ * ((‖σ‖ + 1) / Real.cos θ) ^ k) (fun k => ?_)
      (by rw [div_mul_cancel₀ _ hθ.ne']; exact lt_add_one _)
    · have h2 : ∑' k, a k * σ ^ k = -∑ k ∈ Finset.range N, coeff k f * σ ^ k := by
        rw [tsum_eq_sum (s := Finset.range N) fun k hk => by simp [ha, Finset.mem_range.not.1 hk],
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k hk => by simp [ha, Finset.mem_range.1 hk]
      rwa [h2] at h1
    · by_cases hk : k < N
      · exact Finset.single_le_sum (f := fun k => ‖a k‖ * ((‖σ‖ + 1) / Real.cos θ) ^ k)
          (fun i _ => by positivity) (Finset.mem_range.2 hk)
      · simp only [ha, if_neg hk, norm_zero, zero_mul]
        exact Finset.sum_nonneg fun i _ => by positivity
  have hre (x : X) : (Circle.exp α / τ x : ℂ).re = (τ x * Circle.exp (-α)).re / ‖τ x‖ ^ 2 := by
    rw [div_eq_mul_inv, inv_def, ← mul_assoc, re_mul_ofReal, normSq_eq_norm_sq, div_eq_mul_inv]
    congr 1
    simp only [mul_re, conj_re, conj_im, LogLaplace.re_circle, LogLaplace.im_circle, Real.cos_neg,
      Real.sin_neg]
    ring
  have hw : ∀ᶠ x in l, τ x ≠ 0 ∧ η * ‖(Circle.exp α / τ x : ℂ)‖ ≤ (Circle.exp α / τ x : ℂ).re ∧
      HasBorelSumAlong (f + PowerSeries.mk a) (τ x) (α - (τ x).arg)
        (B x - ∑ k ∈ Finset.range N, coeff k f * τ x ^ k) := by
    filter_upwards [hτ0, hα, hB] with x h0 h1 h2
    refine ⟨h0, ?_, ?_⟩
    · have := norm_pos_iff.2 h0
      rw [hre, norm_div, Circle.norm_coe, le_div_iff₀ (by positivity)]
      refine le_of_eq_of_le ?_ h1
      field_simp
    · rw [sub_eq_add_neg]
      exact AdditionalLemmas.BorelSum.add h2 (hP _ (LogLaplace.cos_pos_of_le h0 hη h1))
  obtain ⟨x₀, hx₀, -, hs₀⟩ := hw.exists
  obtain ⟨g, hg, hga, hgs⟩ := hs₀.exists_ray hx₀
  obtain ⟨C, r, hr, hC⟩ : ∃ C r : ℝ, 0 < r ∧ ∀ t ∈ Icc 0 r, ‖g (t * Circle.exp α)‖ ≤ C * t ^ N := by
    have h1 := hg.isBigO_sub_partialSum_pow N
    have h2 (y : ℂ) : (borelSeries (f + PowerSeries.mk a)).partialSum N y = 0 :=
      Finset.sum_eq_zero fun k hk => by
        simp [borelSeries, borelTransform, FormalMultilinearSeries.ofScalars, ha,
          Finset.mem_range.1 hk]
    simp only [h2, sub_zero, zero_add] at h1
    obtain ⟨C, hC⟩ := h1.bound
    obtain ⟨r, hr, hCr⟩ := Metric.eventually_nhds_iff.1 hC
    refine ⟨C, r / 2, half_pos hr, fun t ht => ?_⟩
    have h3 : ‖(t : ℂ) * Circle.exp α‖ = t := by
      rw [norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_of_nonneg ht.1]
    have h4 := hCr (y := (t : ℂ) * Circle.exp α) (by
      rw [dist_zero_right, h3]
      linarith [ht.2])
    rwa [h3, Real.norm_of_nonneg (pow_nonneg ht.1 N)] at h4
  obtain ⟨K, hK0, hK⟩ := exists_norm_le_of_tendsto_integral (h := fun t : ℝ => g (t * Circle.exp α))
    (fun t ht => ((hga t ht).continuousAt.comp_of_eq (f := fun t : ℝ => (t : ℂ) * Circle.exp α)
      (by fun_prop) rfl).continuousWithinAt) hr hC hgs
  set w₀ : ℂ := Circle.exp α / τ x₀ with hw₀
  have hlarge : ∀ᶠ x in l, ‖w₀‖ ≤ η / 2 * ‖(Circle.exp α / τ x : ℂ)‖ := by
    have h1 : Tendsto (fun x => η / 2 * ‖(Circle.exp α / τ x : ℂ)‖) l atTop := by
      simp only [norm_div, Circle.norm_coe, one_div]
      exact ((tendsto_norm_nhdsNE_zero.comp hτ).inv_tendsto_nhdsGT_zero).const_mul_atTop
        (half_pos hη)
    exact h1.eventually_ge_atTop _
  refine IsBigO.of_bound (2 * K * (2 / η) ^ (N + 2)) ?_
  filter_upwards [hw, hlarge] with x ⟨h0, h1, h2⟩ h3
  obtain ⟨g', hg', hga', hgs'⟩ := h2.exists_ray h0
  set w : ℂ := Circle.exp α / τ x with hwdef
  have hw0 : 0 < ‖w‖ := by
    rw [hwdef, norm_div, Circle.norm_coe]
    exact one_div_pos.2 (norm_pos_iff.2 h0)
  have h4 : η / 2 * ‖w‖ ≤ (w - w₀).re := by
    rw [sub_re]
    linarith [(le_abs_self _).trans (abs_re_le_norm w₀)]
  have h5 := hK w _ (lt_of_lt_of_le (by positivity) h4) (hgs'.congr' ((eventually_ge_atTop 0).mono
    fun R hR => intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le hR] at ht
      simp only [eq_of_hasFPowerSeriesAt_ray hg' hg hga' hga ht.1]))
  have h6 : ‖w - w₀‖ ≤ 2 * ‖w‖ := by
    have h7 : η ≤ 1 := by
      have h8 := h1.trans ((le_abs_self _).trans (abs_re_le_norm w))
      exact le_of_mul_le_mul_right (by rwa [one_mul]) hw0
    refine (norm_sub_le _ _).trans ?_
    nlinarith
  have h7 : ‖τ x‖ = ‖w‖⁻¹ := by
    rw [hwdef, norm_div, Circle.norm_coe, one_div, inv_inv]
  rw [norm_mul, norm_div, Circle.norm_coe, div_one, h7, inv_mul_le_iff₀ hw0] at h5
  refine h5.trans ?_
  rw [norm_pow, h7]
  calc ‖w‖ * (K * (‖w - w₀‖ / (w - w₀).re ^ (N + 2)))
      ≤ ‖w‖ * (K * (2 * ‖w‖ / (η / 2 * ‖w‖) ^ (N + 2))) := by gcongr
    _ = _ := by
      rw [show η / 2 = (2 / η)⁻¹ by rw [inv_div], mul_pow, inv_pow, pow_add ‖w‖, inv_pow]
      have : (2 / η) ≠ 0 := by positivity
      field_simp

end PowerSeries
