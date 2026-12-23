/-
The Łojasiewicz gradient inequality for holomorphic functions.
-/
import Canon.Lemmas.FurtherNotions.VanishingCycles.Lojasiewicz.CurveSelection
import Canon.Lemmas.FurtherNotions.VanishingCycles.Lojasiewicz.TwoCoordinates

/-!
# The Łojasiewicz gradient inequality

Near a zero a holomorphic function `f` of several variables is bounded by a power of its
differential with an exponent greater than one.  Otherwise `f / ‖df‖` and `‖df‖` would be two
coordinates on an analytic set of pairs of a point and a direction of the differential.  With the
first one fixed and the second one tending to zero one would come to a critical zero of `f` at which
`f / ‖df‖` does not tend to zero.

## Main results

* `FurtherNotions.VanishingCycles.exists_eventually_norm_pow_le`
* `FurtherNotions.VanishingCycles.exists_eventually_rpow_le`
-/

open Set Filter Topology Metric Asymptotics

noncomputable section

namespace FurtherNotions.VanishingCycles

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Near a zero of a holomorphic function a power of the function is bounded by the next power of
its differential. -/
theorem exists_eventually_norm_pow_le {f : E → ℂ} {z₀ : E} (hf : AnalyticAt ℂ f z₀)
    (h0 : f z₀ = 0) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ᶠ x in 𝓝 z₀, ‖f x‖ ^ M ≤ ‖fderiv ℂ f x‖ ^ (M + 1) := by
  by_cases h1 : fderiv ℂ f z₀ = 0
  swap
  · refine ⟨1, one_ne_zero, ?_⟩
    have hc : Tendsto (fun x => ‖fderiv ℂ f x‖ ^ 2 - ‖f x‖ ^ 1) (𝓝 z₀)
        (𝓝 (‖fderiv ℂ f z₀‖ ^ 2 - ‖f z₀‖ ^ 1)) :=
      (hf.fderiv.continuousAt.norm.pow 2).sub (hf.continuousAt.norm.pow 1)
    refine (hc.eventually_const_lt (u := 0) ?_).mono fun x hx => (sub_pos.1 hx).le
    have := norm_pos_iff.2 h1
    simp only [h0, norm_zero, pow_one, sub_zero]
    positivity
  by_contra! hcon
  have := FiniteDimensional.proper ℂ E
  have := FiniteDimensional.proper ℂ (E →L[ℂ] ℂ)
  have := FiniteDimensional.complete ℂ E
  obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.eventually_iff.1 hf.eventually_analyticAt
  -- points at which the differential is small against all powers of `f`
  choose x hx hxz using fun k : ℕ => ((hcon (k + 1) k.succ_ne_zero).and_eventually
    (ball_mem_nhds z₀ (Nat.one_div_pos_of_nat (α := ℝ) (n := k)))).exists
  have hxt : Tendsto x atTop (𝓝 z₀) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero
    (fun _ => dist_nonneg) (fun k => (hxz k).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hfx : ∀ k, f (x k) ≠ 0 := fun k h => by
    have := hx k
    rw [h, norm_zero, zero_pow k.succ_ne_zero] at this
    exact this.not_ge (by positivity)
  have hofx : (fun k => f (x k)) =o[atTop] fun k => (‖fderiv ℂ f (x k)‖ : ℂ) :=
    ((isLittleO_fderiv hf h0).comp_tendsto hxt).trans_isBigO (isBigO_of_le _ fun k => by simp)
  have hdx : ∀ᶠ k in atTop, fderiv ℂ f (x k) ≠ 0 := by
    filter_upwards [hofx.bound one_pos] with k hk h
    simp [h, hfx k] at hk
  -- the directions of the differentials accumulate
  let L : ℕ → E →L[ℂ] ℂ := fun k => (‖fderiv ℂ f (x k)‖ : ℂ)⁻¹ • fderiv ℂ f (x k)
  obtain ⟨L₀, -, φ, hφ, hL⟩ := (isCompact_closedBall (0 : E →L[ℂ] ℂ) 1).tendsto_subseq (x := L)
    fun k => by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Complex.norm_real, norm_norm]
      exact inv_mul_le_one
  let F : Option E → (E × (E →L[ℂ] ℂ)) × ℂ × ℂ → ℂ := fun o p => o.elim
    (f (z₀ + p.1.1) - p.2.1 * p.2.2) fun e => fderiv ℂ f (z₀ + p.1.1) e - p.2.2 * (L₀ + p.1.2) e
  let U : Set ((E × (E →L[ℂ] ℂ)) × ℂ × ℂ) := {p | z₀ + p.1.1 ∈ ball z₀ R ∧ p.1.2 ∈ ball 0 1}
  have hU : IsOpen U := (isOpen_ball.preimage (by fun_prop)).inter
    (isOpen_ball.preimage (by fun_prop))
  have hF : ∀ o, DifferentiableOn ℂ (F o) U := fun o p hp => by
    have ha := hball (ball_subset_closedBall hp.1)
    have h2 : DifferentiableAt ℂ (fun p : (E × (E →L[ℂ] ℂ)) × ℂ × ℂ => f (z₀ + p.1.1)) p :=
      ha.differentiableAt.comp p (by fun_prop)
    have h3 : DifferentiableAt ℂ
        (fun p : (E × (E →L[ℂ] ℂ)) × ℂ × ℂ => fderiv ℂ f (z₀ + p.1.1)) p :=
      ha.fderiv.differentiableAt.comp p (f := fun p : (E × (E →L[ℂ] ℂ)) × ℂ × ℂ => z₀ + p.1.1)
        (by fun_prop)
    refine DifferentiableAt.differentiableWithinAt ?_
    cases o
    · exact h2.fun_sub (by fun_prop)
    · exact (h3.clm_apply (by fun_prop)).fun_sub (by fun_prop)
  -- `f / ‖df‖` and `‖df‖` are two coordinates on these points
  have hP : Tendsto (fun k => ((x (φ k) - z₀, L (φ k) - L₀),
      f (x (φ k)) / (‖fderiv ℂ f (x (φ k))‖ : ℂ), (‖fderiv ℂ f (x (φ k))‖ : ℂ))) atTop
      (𝓝 (0 : (E × (E →L[ℂ] ℂ)) × ℂ × ℂ)) := by
    have h2 : Tendsto (fun k => (‖fderiv ℂ f (x k)‖ : ℂ)) atTop (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto _).comp
        (hf.fderiv.continuousAt.norm.tendsto.comp hxt)
      simpa [h1, Function.comp_def] using this
    refine (Tendsto.prodMk_nhds ?_ ?_).prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_)
    · simpa using (hxt.comp hφ.tendsto_atTop).sub_const z₀
    · simpa using hL.sub_const L₀
    · exact hofx.tendsto_div_nhds_zero.comp hφ.tendsto_atTop
    · exact h2.comp hφ.tendsto_atTop
  obtain ⟨m, hm⟩ := exists_eventually_exists_common_zero _ rfl hU
    ⟨by simpa using hR, by simp⟩ hF fun M => hP.frequently (Eventually.frequently (by
      filter_upwards [hφ.tendsto_atTop.eventually hdx, eventually_ge_atTop M,
        hφ.tendsto_atTop.eventually (hofx.bound one_pos)] with k hk hkM hk1
      have hk0 : 0 < ‖fderiv ℂ f (x (φ k))‖ := norm_pos_iff.2 hk
      have hk0' : (‖fderiv ℂ f (x (φ k))‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk0.ne'
      refine ⟨div_ne_zero (hfx _) hk0', hk0', ?_, fun o => ?_⟩
      · have h2 : ‖fderiv ℂ f (x (φ k))‖ <
            (‖f (x (φ k))‖ / ‖fderiv ℂ f (x (φ k))‖) ^ (φ k + 1) := by
          rw [div_pow, lt_div_iff₀ (by positivity), ← pow_succ']
          exact hx (φ k)
        simp only [norm_div, Complex.norm_real, norm_norm] at hk1 ⊢
        refine h2.le.trans (pow_le_pow_of_le_one (by positivity) ((div_le_one hk0).2 (by
          simpa using hk1)) ?_)
        exact hkM.trans ((hφ.id_le k).trans (Nat.le_succ _))
      · cases o
        · simp [F, hk0']
        · simp [F, L, hk0']))
  -- so for a fixed small value of `f / ‖df‖` there are such points near a critical zero
  obtain ⟨δ, hδ, hδm⟩ := nhds_basis_ball.eventually_iff.1 hm
  let u : ℂ := (δ / 2 : ℝ)
  have hu0 : u ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  let t : ℕ → ℂ := fun k => (δ / 2 * (1 / (k + 1 : ℝ)) : ℝ)
  have ht0 : ∀ k, u ^ m * t k ≠ 0 := fun k =>
    mul_ne_zero (pow_ne_zero m hu0) (Complex.ofReal_ne_zero.2 (by positivity))
  have htt : Tendsto (fun k => u ^ m * t k) atTop (𝓝 0) := by
    have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ / 2)
    rw [mul_zero] at h2
    simpa [t, Function.comp_def] using
      ((Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp h2).const_mul (u ^ m)
  choose y hyU hy using fun k => hδm (x := (u, t k)) (by
    have h2 : 1 / (k + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith [k.cast_nonneg (α := ℝ)])
      (by positivity)
    rw [mem_ball_zero_iff, Prod.norm_mk, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), max_lt_iff]
    exact ⟨by linarith, by nlinarith⟩)
  obtain ⟨z, hz, ψ, hψ, hyz⟩ := (isCompact_closedBall z₀ R).tendsto_subseq
    (x := fun k => z₀ + (y k).1) fun k => ball_subset_closedBall (hyU k).1
  have hf1 : ∀ k, f (z₀ + (y k).1) = u * (u ^ m * t k) := fun k => sub_eq_zero.1 (hy k none)
  have hf2 : ∀ k, fderiv ℂ f (z₀ + (y k).1) = (u ^ m * t k) • (L₀ + (y k).2) := fun k => by
    ext e
    exact sub_eq_zero.1 (hy k (some e))
  have hL1 : ∀ k, ‖L₀ + (y k).2‖ ≤ ‖L₀‖ + 1 := fun k =>
    (norm_add_le _ _).trans (by linarith [mem_ball_zero_iff.1 (hyU k).2])
  have hfz : f z = 0 := tendsto_nhds_unique ((hball hz).continuousAt.tendsto.comp hyz) (by
    simpa [Function.comp_def, hf1] using (htt.comp hψ.tendsto_atTop).const_mul u)
  have hdz : fderiv ℂ f z = 0 := tendsto_nhds_unique
    ((hball hz).fderiv.continuousAt.tendsto.comp hyz) (squeeze_zero_norm
      (a := fun k => ‖u ^ m * t (ψ k)‖ * (‖L₀‖ + 1)) (fun k => by
        simp only [Function.comp_apply]
        rw [hf2, norm_smul]
        exact mul_le_mul_of_nonneg_left (hL1 _) (norm_nonneg _)) (by
          simpa using (htt.comp hψ.tendsto_atTop).norm.mul_const (‖L₀‖ + 1)))
  obtain ⟨k, hk⟩ := (((isLittleO_fderiv (hball hz) hfz).comp_tendsto hyz).bound
    (c := ‖u‖ / (2 * (‖L₀‖ + 1))) (by positivity)).exists
  simp only [Function.comp_apply] at hk
  rw [hf1, hf2, norm_mul, norm_smul] at hk
  have h2 : 0 < ‖u ^ m * t (ψ k)‖ := norm_pos_iff.2 (ht0 _)
  have h3 : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have h4 : ‖u‖ / (2 * (‖L₀‖ + 1)) * (‖u ^ m * t (ψ k)‖ * ‖L₀ + (y (ψ k)).2‖) ≤
      ‖u‖ * ‖u ^ m * t (ψ k)‖ / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    have := mul_le_mul_of_nonneg_left (hL1 (ψ k)) (mul_pos h3 h2).le
    linarith
  linarith [mul_pos h3 h2]

/-- **Łojasiewicz gradient inequality.** Near a zero of a holomorphic function a power of the
function with an exponent less than one is bounded by the differential. -/
theorem exists_eventually_rpow_le {f : E → ℂ} {z₀ : E} (hf : AnalyticAt ℂ f z₀) (h0 : f z₀ = 0) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ᶠ x in 𝓝 z₀, ‖f x‖ ^ θ ≤ ‖fderiv ℂ f x‖ := by
  obtain ⟨M, hM, h⟩ := exists_eventually_norm_pow_le hf h0
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  refine ⟨M / (M + 1), by positivity, (div_lt_one (by positivity)).2 (lt_add_one _),
    h.mono fun x hx => ?_⟩
  have h2 := Real.rpow_le_rpow (by positivity) hx (z := ((M : ℝ) + 1)⁻¹) (by positivity)
  rwa [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
    ← Real.rpow_mul (norm_nonneg _), Nat.cast_succ, mul_inv_cancel₀ (by positivity),
    Real.rpow_one] at h2

end FurtherNotions.VanishingCycles
