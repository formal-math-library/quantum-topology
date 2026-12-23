/-
Harmonic functions on the plane off finitely many points that are bounded above.
-/
import Canon.Lemmas.FloerAnalysis.NICE.SurfaceHarmonic
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Harmonic functions that are bounded above

A harmonic function on a plane open set is not positive if it is not positive near the boundary
and near infinity.  A harmonic function off a finite set of points of the plane that is bounded
above near each of them and has a limit at infinity is constant.
-/

open InnerProductSpace Metric Set Filter Topology

namespace FurtherNotions.HitchinFormula

/-- **Maximum principle**: a harmonic function on an open set of the plane is not positive if it
is not positive near the boundary and near infinity. -/
theorem nonpos_of_harmonicOnNhd {O : Set ℂ} (hO : IsOpen O) {f : ℂ → ℝ} (hf : HarmonicOnNhd f O)
    (hinf : ∀ᶠ w in cocompact ℂ, w ∈ O → f w ≤ 0)
    (hfr : ∀ y ∈ frontier O, ∀ᶠ w in 𝓝 y, w ∈ O → f w ≤ 0) : ∀ w ∈ O, f w ≤ 0 := by
  intro w hw
  by_contra hlt
  set V := O ∩ f ⁻¹' Ioi 0 with hV
  have hVo : IsOpen V := hf.continuousOn.isOpen_inter_preimage hO isOpen_Ioi
  have hVO : closure V ⊆ O := by
    intro y hy
    by_contra hyO
    obtain ⟨x, hx, hx'⟩ := ((mem_closure_iff_frequently.1 hy).and_eventually
      (hfr y ⟨closure_mono inter_subset_left hy, fun h => hyO (interior_subset h)⟩)).exists
    exact (hx' hx.1).not_gt hx.2
  have hVc : IsCompact (closure V) := by
    obtain ⟨K, hK, hsub⟩ := mem_cocompact.1 hinf
    refine hK.closure_of_subset fun y hy => ?_
    by_contra hyK
    exact (hsub hyK hy.1 : f y ≤ 0).not_gt hy.2
  refine hlt (FloerAnalysis.nonpos_of_eventuallyEq_of_isLocalMax hVo hVc
    (fun h => noncompact_univ ℂ (h ▸ hVc)) (hf.continuousOn.mono hVO) (fun y hy => ?_)
    (fun z hz => FloerAnalysis.harmonicAt_eventuallyEq_of_isLocalMax (hf z hz.1)) w
    ⟨hw, not_le.1 hlt⟩)
  rw [frontier, hVo.interior_eq] at hy
  exact not_lt.1 fun h => hy.2 ⟨hVO hy.1, h⟩

/-- If `a + ε b ≤ 0` for all positive `ε` then `a ≤ 0`. -/
theorem nonpos_of_forall_pos_add_mul {a b : ℝ} (h : ∀ ε > 0, a + ε * b ≤ 0) : a ≤ 0 := by
  have h1 : Tendsto (fun ε : ℝ => a + ε * b) (𝓝[>] 0) (𝓝 a) := by
    have : Continuous fun ε : ℝ => a + ε * b := by fun_prop
    exact (this.tendsto' 0 a (by simp)).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto h1 (eventually_mem_nhdsWithin.mono h)

/-- A harmonic function off a finite set of points of the plane that is bounded above near each
of them is at most its limit at infinity. -/
theorem le_of_harmonicOnNhd_compl_finite {u : ℂ → ℝ} {S : Set ℂ} (hS : S.Finite)
    (hu : HarmonicOnNhd u Sᶜ) (hb : ∀ z ∈ S, ∃ M : ℝ, ∀ᶠ w in 𝓝[≠] z, u w ≤ M) {l : ℝ}
    (hl : Tendsto u (cocompact ℂ) (𝓝 l)) : ∀ z ∉ S, u z ≤ l := by
  intro z hz
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨K, hK, hsub⟩ := mem_cocompact.1 (hl.eventually_le_const (lt_add_of_pos_right l hη))
  obtain ⟨R, hR⟩ := (hK.isBounded.union (hS.isBounded.union
    Bornology.isBounded_singleton)).subset_ball (0 : ℂ)
  have hKR : K ⊆ ball 0 R := subset_union_left.trans hR
  have hSR : S ⊆ ball 0 R := (subset_union_left.trans subset_union_right).trans hR
  have hzR : z ∈ ball 0 R := hR (Or.inr (Or.inr rfl))
  have hR0 : 0 < R := pos_of_mem_ball hzR
  -- a polynomial with the zeros `S` that is small on the ball
  set p : ℂ → ℂ := fun w => ∏ s ∈ hS.toFinset, (w - s) / ((2 * R : ℝ) : ℂ) with hp
  have hpd : Differentiable ℂ p := by fun_prop
  have hp0 : ∀ w, p w = 0 ↔ w ∈ S := by
    intro w
    have h2 : (2 : ℂ) * R ≠ 0 := by
      exact_mod_cast (by positivity : (2 * R : ℝ) ≠ 0)
    simp [hp, Finset.prod_eq_zero_iff, sub_eq_zero, h2]
  have hp1 : ∀ w ∈ ball (0 : ℂ) R, Real.log ‖p w‖ ≤ 0 := by
    intro w hw
    refine Real.log_nonpos (norm_nonneg _) ?_
    rw [hp, norm_prod]
    refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun s hs => ?_
    have h1 := mem_ball_zero_iff.1 hw
    have h2 := mem_ball_zero_iff.1 (hSR (hS.mem_toFinset.1 hs))
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_le_one (by positivity)]
    linarith [norm_sub_le w s]
  refine sub_nonpos.1 (nonpos_of_forall_pos_add_mul (b := Real.log ‖p z‖) fun ε hε => ?_)
  refine nonpos_of_harmonicOnNhd (O := ball 0 R \ S) (f := fun w => u w - (l + η) +
    ε * Real.log ‖p w‖) (isOpen_ball.sdiff hS.isClosed) (fun w hw => ?_) ?_ (fun y hy => ?_) z
    ⟨hzR, hz⟩
  · exact ((hu w hw.2).sub (harmonicAt_const _)).add
      (((hpd.analyticAt w).harmonicAt_log_norm fun h => hw.2 ((hp0 w).1 h)).const_smul)
  · filter_upwards [(isCompact_closedBall (0 : ℂ) R).compl_mem_cocompact] with w hw hw'
    exact (hw (ball_subset_closedBall hw'.1)).elim
  · rw [(isOpen_ball.sdiff hS.isClosed).frontier_eq] at hy
    by_cases hyS : y ∈ S
    · obtain ⟨M, hM⟩ := hb y hyS
      have h1 : ∀ᶠ w in 𝓝 y, ‖p w‖ < Real.exp ((l + η - M) / ε) := by
        refine (hpd.continuous.norm.tendsto y).eventually_lt_const ?_
        rw [(hp0 y).2 hyS, norm_zero]
        exact Real.exp_pos _
      filter_upwards [h1, eventually_nhdsWithin_iff.1 hM] with w h2 h3 hw
      have h4 := h3 fun h => hw.2 (h ▸ hyS)
      have h5 := (Real.log_lt_iff_lt_exp
        (norm_pos_iff.2 fun h => hw.2 ((hp0 w).1 h))).2 h2
      have h6 := mul_lt_mul_of_pos_left h5 hε
      rw [mul_div_cancel₀ _ hε.ne'] at h6
      linarith
    · have hyK : y ∉ K := fun h => hy.2 ⟨hKR h, hyS⟩
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hyK] with w hwK hw
      have h1 : u w ≤ l + η := hsub hwK
      have h2 := mul_nonpos_of_nonneg_of_nonpos hε.le (hp1 w hw.1)
      linarith

/-- **A harmonic function off a finite set of points of the plane that is bounded above near each
of them and has a limit at infinity is constant.** -/
theorem eq_of_harmonicOnNhd_compl_finite {u : ℂ → ℝ} {S : Set ℂ} (hS : S.Finite)
    (hu : HarmonicOnNhd u Sᶜ) (hb : ∀ z ∈ S, ∃ M : ℝ, ∀ᶠ w in 𝓝[≠] z, u w ≤ M) {l : ℝ}
    (hl : Tendsto u (cocompact ℂ) (𝓝 l)) : ∀ z ∉ S, u z = l := by
  have hle := le_of_harmonicOnNhd_compl_finite hS hu hb hl
  intro z hz
  by_contra hne
  have hlt : ∀ w ∉ S, u w < l := by
    intro w hw
    refine (hle w hw).lt_of_ne fun hwl => ?_
    have hA : IsOpen (Sᶜ ∩ u ⁻¹' {l}) := by
      refine isOpen_iff_mem_nhds.2 fun x hx => ?_
      have hxS := hS.isClosed.isOpen_compl.mem_nhds hx.1
      have hxl : u x = l := hx.2
      have hmax : IsLocalMax u x := by
        filter_upwards [hxS] with y hy
        rw [hxl]
        exact hle y hy
      filter_upwards [hxS, FloerAnalysis.harmonicAt_eventuallyEq_of_isLocalMax (hu x hx.1) hmax]
        with y hy hy'
      exact ⟨hy, hy'.trans hxl⟩
    have hB : IsOpen (Sᶜ ∩ u ⁻¹' {l}ᶜ) :=
      hu.continuousOn.isOpen_inter_preimage hS.isClosed.isOpen_compl isOpen_compl_singleton
    obtain ⟨x, hx, hxA, hxB⟩ :=
      (hS.countable.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected _ _ hA hB
        (fun x hx => (em (u x = l)).imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩)
        ⟨w, hw, hw, hwl⟩ ⟨z, hz, hz, hne⟩
    exact hxB.2 hxA.2
  obtain ⟨R, hR⟩ := (hS.isBounded.union Bornology.isBounded_singleton).subset_ball (0 : ℂ)
  have hR0 : 0 < R := pos_of_mem_ball (hR (Or.inr rfl) : (0 : ℂ) ∈ ball 0 R)
  have hSR : ∀ w : ℂ, R ≤ ‖w‖ → w ∉ S := fun w hw hwS =>
    (mem_ball_zero_iff.1 (hR (Or.inl hwS))).not_ge hw
  obtain ⟨x, hx, hxmax⟩ := (isCompact_sphere (0 : ℂ) R).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 hR0.le)
    (hu.continuousOn.mono fun w hw => hSR w (mem_sphere_zero_iff_norm.1 hw).ge)
  obtain ⟨l', hxl', hl'⟩ := exists_between (hlt x (hSR x (mem_sphere_zero_iff_norm.1 hx).ge))
  have key : ∀ w : ℂ, R < ‖w‖ → u w ≤ l' := by
    intro w hw
    refine sub_nonpos.1 (nonpos_of_forall_pos_add_mul (b := -Real.log ‖w / R‖) fun ε hε => ?_)
    have hlog : ∀ y : ℂ, R < ‖y‖ → 0 ≤ Real.log ‖y / R‖ := fun y hy => by
      refine Real.log_nonneg ?_
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR0.le]
      exact (one_le_div hR0).2 hy.le
    refine nonpos_of_harmonicOnNhd (O := {w | R < ‖w‖})
      (f := fun w => u w - l' + ε * -Real.log ‖w / R‖) (isOpen_lt continuous_const continuous_norm)
      (fun y hy => ?_) ?_ (fun y hy => ?_) w hw
    · have h0 : y / R ≠ 0 :=
        div_ne_zero (norm_pos_iff.1 (hR0.trans hy)) (Complex.ofReal_ne_zero.2 hR0.ne')
      exact ((hu y (hSR y hy.le)).sub (harmonicAt_const _)).add
        ((AnalyticAt.harmonicAt_log_norm (f := fun y : ℂ => y / R) (by fun_prop) h0).neg.const_smul)
    · filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop
        (Real.exp ((l - l') / ε) * R)] with y hy hyR
      have h1 : (l - l') / ε ≤ Real.log ‖y / R‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR0.le,
          Real.le_log_iff_exp_le (div_pos (hR0.trans hyR) hR0)]
        exact (le_div_iff₀ hR0).2 hy
      rw [div_le_iff₀ hε] at h1
      linarith [hle y (hSR y (le_of_lt hyR))]
    · have hyR : ‖y‖ = R := (frontier_lt_subset_eq continuous_const continuous_norm hy).symm
      have h1 : u y < l' := (hxmax (mem_sphere_zero_iff_norm.2 hyR)).trans_lt hxl'
      filter_upwards [(hu y (hSR y hyR.ge)).1.continuousAt.eventually_lt_const h1] with v hv hvR
      have h2 := mul_nonneg hε.le (hlog v hvR)
      linarith
  obtain ⟨w, hw, hw'⟩ := ((hl.eventually_const_lt hl').and
    (tendsto_norm_cocompact_atTop.eventually_gt_atTop R)).exists
  exact (key w hw').not_gt hw

end FurtherNotions.HitchinFormula
