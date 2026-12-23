/-
Borel resummations have the asymptotic expansion that they resum.
-/
import Canon.Lemmas.GukovManolescu.BorelResummation

/-!
# The asymptotic expansion of a Borel resummation

The Borel sums of a formal power series along a ray have that series as their asymptotic expansion
(Watson's lemma).  So a series in `q = e^h` whose values are the means of the lateral Borel sums of
a formal series in `h` has that series as its expansion as `h → 0⁻`.

## Main results

* `AdditionalLemmas.BorelSum.isBigO_sub_sum`: Watson's lemma along a ray.
* `AdditionalLemmas.BorelSum.exists_forall_hasBorelSumAlong`: the lateral sums at all points of a ray are
  taken in one direction.
* `AdditionalLemmas.KnotSeries.IsBorelResummation.hasExpExpansion`: a Borel resummation has the expansion
  that it resums.
-/

open Complex Filter MeasureTheory Set PowerSeries Asymptotics
open scoped Nat Topology

namespace AdditionalLemmas.BorelSum

/-- The exponential factor of a Laplace integral is bounded by that of the real part. -/
theorem norm_exp_neg_mul_le {z : ℂ} {u b : ℝ} (hu : 0 < u) (hb : b ≤ z.re) :
    ‖cexp (-(z * u))‖ ≤ Real.exp (-b * u) := by
  rw [Complex.norm_exp, Real.exp_le_exp]
  have h1 : (-(z * u)).re = -(z.re * u) := by simp
  rw [h1]
  nlinarith

/-- The Laplace transform of a bounded function is differentiable on the right half plane. -/
theorem differentiableAt_laplace {W : ℝ → ℂ} {M : ℝ}
    (hW : Continuous W) (hM : ∀ u, 0 < u → ‖W u‖ ≤ M) {c : ℂ} (hc : 0 < c.re) :
    DifferentiableAt ℂ (fun c : ℂ => ∫ u in Ioi (0 : ℝ), cexp (-(c * u)) * W u) c := by
  have hb : 0 < c.re / 2 := by positivity
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-(c.re / 2) * u)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hint1 : IntegrableOn (fun u : ℝ => u * Real.exp (-(c.re / 2) * u)) (Ioi 0) := by
    simpa [mul_comm] using LogLaplace.integrableOn_pow_mul_exp 1 hb
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := {z : ℂ | c.re / 2 < z.re})
    (F' := fun z u => -u * cexp (-(z * u)) * W u)
    (bound := fun u => u * Real.exp (-(c.re / 2) * u) * M)
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using by linarith))
    (Eventually.of_forall fun z => (by fun_prop : Continuous _).aestronglyMeasurable) ?_
    (by fun_prop : Continuous _).aestronglyMeasurable ?_ (hint1.mul_const M) ?_).2.differentiableAt
  · refine (hint.mul_const M).mono' (by fun_prop : Continuous _).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    rw [norm_mul]
    exact mul_le_mul (norm_exp_neg_mul_le hu (by linarith)) (hM u hu) (norm_nonneg _)
      (Real.exp_pos _).le
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu z hz => ?_
    have hu0 : 0 ≤ u := (mem_Ioi.1 hu).le
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hu0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_exp_neg_mul_le hu (le_of_lt hz)) hu0)
      (hM u hu) (norm_nonneg _) (mul_nonneg hu0 (Real.exp_pos _).le)
  · refine Eventually.of_forall fun u z _ => ?_
    have h1 : HasDerivAt (fun z : ℂ => -(z * u)) (-(1 * (u : ℂ))) z :=
      ((hasDerivAt_id' z).mul_const (u : ℂ)).fun_neg
    refine (h1.cexp.mul_const (W u)).congr_deriv ?_
    ring

/-- The primitive of the integrand of a Borel sum, and the sums at the shorter points of the ray as
Laplace transforms of it. -/
theorem exists_primitive {f : PowerSeries ℂ} {τ s : ℂ} {θ : ℝ} (hθ : 0 < Real.cos θ)
    (h : HasBorelSumAlong f τ θ s) :
    ∃ (W : ℝ → ℂ) (M : ℝ), Continuous W ∧ (∀ u, 0 < u → ‖W u‖ ≤ M) ∧
      (∀ N : ℕ, (∀ k < N, coeff k f = 0) → ∃ C : ℝ, ∀ u, 0 < u → ‖W u‖ ≤ C * u ^ (N + 1)) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, HasBorelSumAlong f (x * τ) θ ((x : ℂ)⁻¹ *
        (Circle.exp θ * ((x : ℂ)⁻¹ - 1) *
          ∫ u in Ioi (0 : ℝ), cexp (-(Circle.exp θ * ((x : ℂ)⁻¹ - 1) * u)) * W u)) := by
  obtain ⟨g, hg, ha, hs⟩ := h
  set e : ℂ := ((Circle.exp θ : Circle) : ℂ) with he
  have hre : e.re = Real.cos θ := LogLaplace.re_circle θ
  have he1 : ‖e‖ = 1 := Circle.norm_coe _
  set w : ℝ → ℂ := fun t => e * cexp (-(max t 0 * e)) * g ((max t 0 : ℝ) * e * τ) with hw
  have hwc : Continuous w := by
    have h1 := (continuousOn_integrand ha).comp_continuous (f := fun t : ℝ => max t 0)
      (continuous_id.max continuous_const) fun t => mem_Ici.2 (le_max_right t 0)
    exact h1
  have hw0 : ∀ {t : ℝ}, 0 ≤ t → w t = e * cexp (-(t * e)) * g (t * e * τ) := fun {t} ht => by
    simp only [hw, max_eq_left ht]
  set W : ℝ → ℂ := fun u => ∫ t in (0 : ℝ)..u, w t with hWdef
  have hW : Continuous W := intervalIntegral.continuous_primitive
    (fun _ _ => hwc.intervalIntegrable _ _) 0
  have hWs : Tendsto W atTop (𝓝 s) := hs.congr' ((eventually_ge_atTop 0).mono fun R hR =>
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le hR] at ht
      exact (hw0 ht.1).symm)
  obtain ⟨M, hM⟩ : ∃ M, ∀ u, 0 < u → ‖W u‖ ≤ M := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hWs.norm.eventually_le_const (lt_add_one ‖s‖))
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := N)).exists_bound_of_continuousOn
      hW.continuousOn
    refine ⟨max C (‖s‖ + 1), fun x hx => ?_⟩
    rcases le_total x N with h | h
    · exact (hC x ⟨hx.le, h⟩).trans (le_max_left _ _)
    · exact (hN x h).trans (le_max_right _ _)
  refine ⟨W, M, hW, hM, fun N hN => ?_, fun x hx => ?_⟩
  · -- near `0` the integrand is of order `N`
    have h1 := hg.isBigO_sub_partialSum_pow N
    have h2 : ∀ y, (borelSeries f).partialSum N y = 0 := fun y =>
      Finset.sum_eq_zero fun k hk => by
        simp [borelSeries, borelTransform, FormalMultilinearSeries.ofScalars,
          hN k (Finset.mem_range.1 hk)]
    simp only [h2, sub_zero, zero_add] at h1
    obtain ⟨C, hC⟩ := h1.bound
    obtain ⟨r, hr, hCr⟩ := Metric.eventually_nhds_iff.1 hC
    set ρ : ℝ := r / (‖τ‖ + 1) with hρ
    have hτ : 0 < ‖τ‖ + 1 := by positivity
    have hρ0 : 0 < ρ := div_pos hr hτ
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 one_pos)
    have h3 : ∀ t : ℝ, 0 ≤ t → t < ρ → ‖w t‖ ≤ |C| * (t * ‖τ‖) ^ N := fun t ht htρ => by
      have hn : ‖(t : ℂ) * e * τ‖ = t * ‖τ‖ := by
        rw [norm_mul, norm_mul, he1, mul_one, Complex.norm_real, Real.norm_of_nonneg ht]
      have hlt : t * ‖τ‖ < r := by
        calc t * ‖τ‖ ≤ t * (‖τ‖ + 1) := by nlinarith
          _ < r := by rwa [hρ, lt_div_iff₀ hτ] at htρ
      have h4 := hCr (y := (t : ℂ) * e * τ) (by rwa [dist_zero_right, hn])
      rw [hn, Real.norm_of_nonneg (by positivity)] at h4
      rw [hw0 ht, norm_mul, norm_mul, he1, one_mul, Complex.norm_exp]
      have h5 : Real.exp (-(t * e)).re ≤ 1 := by
        rw [Real.exp_le_one_iff]
        simp only [neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hre]
        nlinarith
      calc Real.exp (-(t * e)).re * ‖g (t * e * τ)‖ ≤ 1 * (|C| * (t * ‖τ‖) ^ N) :=
            mul_le_mul h5 (h4.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
              (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    refine ⟨|C| * ‖τ‖ ^ N + M / ρ ^ (N + 1), fun u hu => ?_⟩
    rcases lt_or_ge u ρ with huρ | huρ
    · have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (f := w) (a := 0) (b := u)
        (C := |C| * ‖τ‖ ^ N * u ^ N) fun t ht => by
          rw [uIoc_of_le hu.le] at ht
          refine (h3 t ht.1.le (ht.2.trans_lt huρ)).trans ?_
          rw [mul_pow, mul_assoc, mul_comm (t ^ N)]
          gcongr
          · exact ht.1.le
          · exact ht.2
      rw [sub_zero, abs_of_pos hu] at h4
      refine h4.trans ?_
      rw [mul_assoc, ← pow_succ, add_mul]
      exact le_add_of_nonneg_right (by positivity)
    · refine (hM u hu).trans ?_
      have h4 : M ≤ M / ρ ^ (N + 1) * u ^ (N + 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        gcongr
      rw [add_mul]
      exact h4.trans (le_add_of_nonneg_left (by positivity))
  · set c : ℂ := e * ((x : ℂ)⁻¹ - 1) with hc
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.1.ne'
    have hcr : c = (x⁻¹ - 1 : ℝ) * e := by
      rw [hc]
      push_cast
      ring
    have hx1 : 0 < x⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hx.1).2 hx.2)
    have hcre : 0 < c.re := by
      rw [hcr, Complex.re_ofReal_mul, hre]
      exact mul_pos hx1 hθ
    refine ⟨g, hg, fun t ht => ?_, ?_⟩
    · have h1 := ha (t * x) (mul_nonneg ht hx.1.le)
      rwa [show ((t * x : ℝ) : ℂ) * e * τ = t * e * (x * τ) by push_cast; ring] at h1
    -- integration by parts
    have hderiv : ∀ u : ℝ, HasDerivAt (fun u : ℝ => cexp (-(c * u)) * W u)
        (-c * (cexp (-(c * u)) * W u) + cexp (-(c * u)) * w u) u := fun u => by
      have h1 : HasDerivAt (fun u : ℝ => cexp (-(c * u))) (cexp (-(c * u)) * (-(c * 1))) u :=
        (((hasDerivAt_id' u).ofReal_comp.const_mul c).fun_neg).cexp
      have h2 : HasDerivAt W (w u) u :=
        intervalIntegral.integral_hasDerivAt_right (hwc.intervalIntegrable _ _)
          (hwc.stronglyMeasurableAtFilter _ _) hwc.continuousAt
      refine (h1.mul h2).congr_deriv ?_
      ring
    have hparts : ∀ X : ℝ, ∫ u in (0 : ℝ)..X, cexp (-(c * u)) * w u =
        cexp (-(c * X)) * W X + c * ∫ u in (0 : ℝ)..X, cexp (-(c * u)) * W u := fun X => by
      have hW0 : W 0 = 0 := intervalIntegral.integral_same
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := X)
        (fun u _ => hderiv u) ((by fun_prop : Continuous _).intervalIntegrable _ _)
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, hW0, mul_zero, sub_zero] at h1
      rw [← h1]
      ring
    have hint : IntegrableOn (fun u : ℝ => cexp (-(c * u)) * W u) (Ioi 0) := by
      refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hcre) 0).mul_const M).mono'
        (by fun_prop : Continuous _).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
      rw [norm_mul]
      exact mul_le_mul (norm_exp_neg_mul_le hu le_rfl) (hM u hu) (norm_nonneg _)
        (Real.exp_pos _).le
    have hlim : Tendsto (fun X : ℝ => ∫ u in (0 : ℝ)..X, cexp (-(c * u)) * w u) atTop
        (𝓝 (c * ∫ u in Ioi (0 : ℝ), cexp (-(c * u)) * W u)) := by
      simp only [hparts]
      have h1 : Tendsto (fun X : ℝ => cexp (-(c * X)) * W X) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun X hX => ?_)
          (a := fun X : ℝ => Real.exp (-c.re * X) * M) ?_
        · rw [norm_mul]
          exact mul_le_mul (norm_exp_neg_mul_le hX le_rfl) (hM X hX) (norm_nonneg _)
            (Real.exp_pos _).le
        · have h2 : Tendsto (fun X : ℝ => -c.re * X) atTop atBot :=
            tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hcre)
          simpa using (Real.tendsto_exp_atBot.comp h2).mul_const M
      simpa using h1.add ((intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).const_mul c)
    have hsub : ∀ R : ℝ, 0 ≤ R → ∫ t in (0 : ℝ)..R, e * cexp (-(t * e)) * g (t * e * (x * τ)) =
        (x : ℂ)⁻¹ * ∫ u in (0 : ℝ)..(x * R), cexp (-(c * u)) * w u := fun R hR => by
      have h1 := intervalIntegral.integral_comp_mul_left (a := 0) (b := R)
        (fun u : ℝ => cexp (-(c * u)) * w u) hx.1.ne'
      rw [mul_zero] at h1
      rw [Complex.real_smul, Complex.ofReal_inv] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hR] at ht
      simp only [hw0 (mul_nonneg hx.1.le ht.1)]
      have h2 : cexp (-(t * e)) = cexp (-(c * (x * t : ℝ))) * cexp (-((x * t : ℝ) * e)) := by
        rw [← Complex.exp_add, hc]
        congr 1
        push_cast
        field_simp
        ring
      rw [h2, show ((x * t : ℝ) : ℂ) * e * τ = t * e * (x * τ) by push_cast; ring]
      ring
    exact ((hlim.comp (tendsto_id.const_mul_atTop hx.1)).const_mul _).congr'
      ((eventually_ge_atTop 0).mono fun R hR => (hsub R hR).symm)

/-- **Watson's lemma.**  The sums at the shorter points of a ray have the series as their asymptotic
expansion. -/
theorem isBigO_sub_sum {f : PowerSeries ℂ} {τ s : ℂ} {θ : ℝ} (hθ : 0 < Real.cos θ)
    (h : HasBorelSumAlong f τ θ s) {B : ℝ → ℂ}
    (hB : ∀ x ∈ Ioo (0 : ℝ) 1, HasBorelSumAlong f (x * τ) θ (B x)) (N : ℕ) :
    (fun x : ℝ => B x - ∑ k ∈ Finset.range N, coeff k f * (x * τ) ^ k) =O[𝓝[>] 0]
      fun x : ℝ => x ^ N := by
  -- the terms of order less than `N` are taken away
  set a : ℕ → ℂ := fun k => if k < N then -coeff k f else 0 with ha
  have hP : ∀ σ : ℂ, HasBorelSumAlong (PowerSeries.mk a) σ θ
      (-∑ k ∈ Finset.range N, coeff k f * σ ^ k) := fun σ => by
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
  obtain ⟨W, M, hW, hM, hC, hsum⟩ := exists_primitive hθ (add h (hP τ))
  obtain ⟨C, hC⟩ := hC N fun k hk => by simp [ha, hk]
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 1 one_pos)
  refine IsBigO.of_bound (C * (N + 1)! * (2 / Real.cos θ) ^ (N + 2)) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
  have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (by norm_num)⟩
  have h1 := LogLaplace.sum_unique (add (hB x hx1) (hP (x * τ))) (hsum x hx1)
  rw [← sub_eq_add_neg] at h1
  have hx2 : x⁻¹ / 2 ≤ x⁻¹ - 1 := by
    have h2 : 2 ≤ x⁻¹ := by rw [le_inv_comm₀ two_pos hx.1]; linarith [hx.2]
    linarith
  have hxi : 0 < x⁻¹ := inv_pos.2 hx.1
  set b : ℝ := (x⁻¹ - 1) * Real.cos θ with hb
  have hb0 : 0 < b := mul_pos (by linarith) hθ
  have hcre : ((Circle.exp θ : ℂ) * ((x : ℂ)⁻¹ - 1)).re = b := by
    rw [show ((x : ℂ)⁻¹ - 1) = ((x⁻¹ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.re_mul_ofReal,
      LogLaplace.re_circle, mul_comm]
  have hL : ‖∫ u in Ioi (0 : ℝ), cexp (-((Circle.exp θ : ℂ) * ((x : ℂ)⁻¹ - 1) * u)) * W u‖ ≤
      C * ((N + 1)! / b ^ (N + 2)) := by
    have h2 : ∫ u in Ioi (0 : ℝ), u ^ (N + 1) * Real.exp (-(u * b)) = (N + 1)! / b ^ (N + 2) := by
      have h3 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ((N + 1 : ℕ) : ℝ) + 1)
        (by positivity) hb0
      rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right] at h3
      simp only [Real.rpow_natCast, mul_comm b] at h3
      rw [h3, ← Nat.cast_succ, Real.rpow_natCast, one_div, inv_pow, div_eq_inv_mul]
    rw [← h2, ← integral_const_mul]
    refine norm_integral_le_of_norm_le
      ((LogLaplace.integrableOn_pow_mul_exp (N + 1) hb0).const_mul C)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    rw [norm_mul, ← mul_assoc, mul_comm]
    refine mul_le_mul (hC u hu) ((norm_exp_neg_mul_le hu hcre.ge).trans_eq ?_) (norm_nonneg _)
      (mul_nonneg hC0 (pow_nonneg (le_of_lt hu) _))
    ring_nf
  rw [h1, norm_mul, norm_mul, norm_mul, Circle.norm_coe, one_mul, ← Complex.ofReal_inv,
    Complex.norm_real, Real.norm_of_nonneg hxi.le, Real.norm_of_nonneg (pow_nonneg hx.1.le N)]
  have h3 : ‖((x⁻¹ : ℝ) : ℂ) - 1‖ ≤ x⁻¹ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have h4 : (N + 1)! / b ^ (N + 2) ≤ (N + 1)! * (2 / Real.cos θ * x) ^ (N + 2) := by
    rw [div_eq_mul_inv, ← inv_pow]
    have h5 : b⁻¹ ≤ 2 / Real.cos θ * x := by
      rw [inv_le_comm₀ hb0 (by have := hx.1; positivity)]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hx2 hθ.le)
      have := hx.1.ne'
      field_simp
    have := inv_nonneg.2 hb0.le
    gcongr
  push_cast at hL
  calc x⁻¹ * (‖((x⁻¹ : ℝ) : ℂ) - 1‖ * _) ≤
        x⁻¹ * (x⁻¹ * (C * ((N + 1)! * (2 / Real.cos θ * x) ^ (N + 2)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h3
        (le_trans (by simpa using hL) (mul_le_mul_of_nonneg_left h4 hC0))
        (norm_nonneg _) hxi.le) hxi.le
    _ = C * (N + 1)! * (2 / Real.cos θ) ^ (N + 2) * x ^ N := by
      have := hx.1.ne'
      rw [mul_pow, pow_add x N 2]
      field_simp

/-- The sums at the shorter points of a ray are analytic in the point. -/
theorem exists_analyticOnNhd {f : PowerSeries ℂ} {τ s : ℂ} {θ : ℝ} (hθ : 0 < Real.cos θ)
    (h : HasBorelSumAlong f τ θ s) :
    ∃ B : ℝ → ℂ, AnalyticOnNhd ℝ B (Ioo 0 1) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, HasBorelSumAlong f (x * τ) θ (B x) := by
  obtain ⟨W, M, hW, hM, -, hsum⟩ := exists_primitive hθ h
  refine ⟨_, fun x hx => ?_, hsum⟩
  have h1 : AnalyticAt ℝ (fun x : ℝ => (x : ℂ)⁻¹) x :=
    (Complex.ofRealCLM.analyticAt x).inv (Complex.ofReal_ne_zero.2 hx.1.ne')
  have h2 : AnalyticAt ℝ (fun x : ℝ => (Circle.exp θ : ℂ) * ((x : ℂ)⁻¹ - 1)) x :=
    analyticAt_const.mul (h1.sub analyticAt_const)
  have h3 : 0 < ((Circle.exp θ : ℂ) * ((x : ℂ)⁻¹ - 1)).re := by
    rw [show ((x : ℂ)⁻¹ - 1) = ((x⁻¹ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.re_mul_ofReal,
      LogLaplace.re_circle]
    exact mul_pos hθ (sub_pos.2 ((one_lt_inv₀ hx.1).2 hx.2))
  have h4 : AnalyticAt ℂ (fun c : ℂ => ∫ u in Ioi (0 : ℝ), cexp (-(c * u)) * W u)
      ((Circle.exp θ : ℂ) * ((x : ℂ)⁻¹ - 1)) :=
    DifferentiableOn.analyticAt (s := {c : ℂ | 0 < c.re})
      (fun c hc => (differentiableAt_laplace hW hM hc).differentiableWithinAt)
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds h3)
  exact h1.mul (h2.mul (AnalyticAt.comp
    (g := fun c : ℂ => ∫ u in Ioi (0 : ℝ), cexp (-(c * u)) * W u)
    (f := fun x : ℝ => (Circle.exp θ : ℂ) * ((x : ℂ)⁻¹ - 1)) h4.restrictScalars h2))

/-- **One direction serves all points of a ray.**  If the sums of a series at the points `x τ`,
`0 < x ≤ 1`, are the same in all directions near the limit of a filter, how near may depend on `x`,
then a single direction gives all of them: the sums in two fixed directions agree at uncountably
many points, so everywhere. -/
theorem exists_forall_hasBorelSumAlong {f : PowerSeries ℂ} {τ : ℂ} {l : Filter ℝ}
    [l.IsCountablyGenerated] [l.NeBot] (hl : ∀ᶠ θ in l, 0 < Real.cos θ) {S : ℝ → ℂ}
    (hS : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ᶠ θ in l, HasBorelSumAlong f (x * τ) θ (S x)) :
    ∃ θ : ℝ, 0 < Real.cos θ ∧ HasBorelSumAlong f τ θ (S 1) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, HasBorelSumAlong f (x * τ) θ (S x) := by
  obtain ⟨U, hU⟩ := l.exists_antitone_basis
  have h1 := hS 1 ⟨one_pos, le_rfl⟩
  rw [Complex.ofReal_one, one_mul] at h1
  obtain ⟨n₀, -, hn₀⟩ := hU.1.eventually_iff.1 (hl.and h1)
  set A : ℕ → Set ℝ := fun n =>
    {x | x ∈ Ioo (0 : ℝ) 1 ∧ ∀ θ ∈ U n, HasBorelSumAlong f (x * τ) θ (S x)} with hA
  obtain ⟨n, hn⟩ : ∃ n, ¬ (A n).Countable := by
    by_contra! hcon
    have h2 : (Ioo (0 : ℝ) 1).Countable := (countable_iUnion hcon).mono fun x hx => by
      obtain ⟨n, -, hn⟩ := hU.1.eventually_iff.1 (hS x ⟨hx.1, hx.2.le⟩)
      exact mem_iUnion.2 ⟨n, hx, fun θ hθ => hn hθ⟩
    exact Cardinal.Real.Ioo_countable_iff.1 h2 |>.not_gt one_pos
  obtain ⟨x₀, hx₀, hacc⟩ : ∃ x₀ ∈ A n, ∃ᶠ x in 𝓝[≠] x₀, x ∈ A n := by
    by_contra! hcon
    have h2 : DiscreteTopology (A n) := discreteTopology_subtype_iff.2 fun x hx => by
      exact disjoint_iff.1 (disjoint_principal_right.2 (hcon x hx))
    exact hn (countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance))
  choose! B hBa hB using fun θ (hθ : θ ∈ U n₀) =>
    exists_analyticOnNhd (hn₀ hθ).1 (hn₀ hθ).2
  have heq : ∀ θ ∈ U (max n n₀), ∀ θ' ∈ U (max n n₀), EqOn (B θ) (B θ') (Ioo 0 1) := by
    intro θ hθ θ' hθ'
    have h2 := hU.2 (le_max_left n n₀)
    have h3 := hU.2 (le_max_right n n₀)
    refine (hBa θ (h3 hθ)).eqOn_of_preconnected_of_frequently_eq (hBa θ' (h3 hθ'))
      isPreconnected_Ioo hx₀.1 (hacc.mono fun x hx => ?_)
    exact (LogLaplace.sum_unique (hB θ (h3 hθ) x hx.1) (hx.2 θ (h2 hθ))).trans
      (LogLaplace.sum_unique (hx.2 θ' (h2 hθ')) (hB θ' (h3 hθ') x hx.1))
  obtain ⟨θ₁, hθ₁⟩ := hU.1.mem_of_mem (i := max n n₀) trivial |> Filter.nonempty_of_mem
  have h3 := hU.2 (le_max_right n n₀)
  refine ⟨θ₁, (hn₀ (h3 hθ₁)).1, (hn₀ (h3 hθ₁)).2, fun x hx => ?_⟩
  obtain ⟨θ', hθ', hθ''⟩ := ((hS x ⟨hx.1, hx.2.le⟩).and
    (hU.1.mem_of_mem (i := max n n₀) trivial)).exists
  rw [LogLaplace.sum_unique hθ' (hB θ' (h3 hθ'') x hx), ← heq θ₁ hθ₁ θ' hθ'' hx]
  exact hB θ₁ (h3 hθ₁) x hx

end AdditionalLemmas.BorelSum

namespace AdditionalLemmas.KnotSeries

open GukovManolescu

/-- **A Borel resummation has the asymptotic expansion that it resums.** -/
theorem IsBorelResummation.hasExpExpansion {a : ℕ → ℚ} {F : HahnSeries ℚ ℚ}
    (hF : IsBorelResummation a F) : HasExpExpansion F fun r => a r := by
  refine ⟨eventually_mem_nhdsWithin.mono fun h hh => (hasSum_evalExp_of_neg hF.1 hh).summable,
    fun N => ?_⟩
  obtain ⟨l, hl, H⟩ := (nhdsLT_basis (0 : ℝ)).eventually_iff.1 hF.2
  choose! S₁ S₂ hu hd hv using fun h (hh : h ∈ Ioo l 0) => H hh
  set f : PowerSeries ℂ := PowerSeries.mk fun r => (a r : ℂ) with hf
  set τ : ℝ := l / 2 with hτ
  have hτ0 : τ < 0 := by linarith
  have hmem : ∀ x ∈ Ioc (0 : ℝ) 1, x * τ ∈ Ioo l 0 := fun x hx =>
    ⟨by nlinarith [hx.1, hx.2], mul_neg_of_pos_of_neg hx.1 hτ0⟩
  have hcos : ∀ᶠ θ : ℝ in 𝓝 0, 0 < Real.cos θ :=
    Real.continuous_cos.continuousAt.eventually (lt_mem_nhds (by simp))
  have key : ∀ (L : Filter ℝ) [L.IsCountablyGenerated] [L.NeBot], L ≤ 𝓝 0 → ∀ S : ℝ → ℂ,
      (∀ h ∈ Ioo l 0, ∀ᶠ θ in L, HasBorelSumAlong f h θ (S h)) →
      (fun x : ℝ => S (x * τ) - ∑ k ∈ Finset.range N, coeff k f * (x * τ) ^ k) =O[𝓝[>] 0]
        fun x : ℝ => x ^ N := fun L _ _ hL S hS => by
    obtain ⟨θ, hθ, h1, h2⟩ := BorelSum.exists_forall_hasBorelSumAlong (f := f) (τ := τ) (l := L)
      (S := fun x => S (x * τ)) (hcos.filter_mono hL) fun x hx => by
        simpa using hS _ (hmem x hx)
    exact BorelSum.isBigO_sub_sum hθ h1 h2 N
  have h1 := ((key (𝓝[>] 0) nhdsWithin_le_nhds S₁ hu).add
    (key (𝓝[<] 0) nhdsWithin_le_nhds S₂ hd)).const_mul_left (1 / 2 : ℂ)
  have h2 : (fun x : ℝ => evalExp F (x * τ) - ∑ k ∈ Finset.range N, (a k : ℝ) * (x * τ) ^ k)
      =O[𝓝[>] 0] fun x : ℝ => x ^ N := by
    refine IsBigO.of_norm_left (h1.norm_left.congr' ?_ .rfl)
    filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
    rw [← Complex.norm_real, Complex.ofReal_sub, ofReal_evalExp, hv _ (hmem x ⟨hx.1, hx.2.le⟩)]
    congr 1
    simp only [hf, coeff_mk]
    push_cast
    ring
  have h3 : Tendsto (fun h : ℝ => h / τ) (𝓝[<] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun h hh =>
      div_pos_of_neg_of_neg hh hτ0⟩
    have h4 : Tendsto (fun h : ℝ => h / τ) (𝓝 0) (𝓝 (0 / τ)) :=
      (continuous_id.div_const τ).tendsto 0
    rw [zero_div] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  refine ((h2.comp_tendsto h3).congr_left fun h => ?_).trans
    ((isBigO_const_mul_self ((τ ^ N)⁻¹) (fun h : ℝ => h ^ N) (𝓝[<] 0)).congr_left fun h => ?_)
  · simp only [Function.comp_apply, div_mul_cancel₀ _ hτ0.ne]
  · exact ((div_pow h τ N).trans (div_eq_inv_mul _ _)).symm

end AdditionalLemmas.KnotSeries
