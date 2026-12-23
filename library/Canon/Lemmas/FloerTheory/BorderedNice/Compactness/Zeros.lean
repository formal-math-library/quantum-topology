/-
Almost holomorphic maps close to a holomorphic one take its values.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.MaximumPrinciple
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Values nearby

Let almost holomorphic maps converge uniformly on a closed disc to a map that takes a value at the
centre and not on the circle.  Then they take the value inside: else the inverse of the difference
would be almost holomorphic and larger at the centre than on the circle.

## Main results

* `FloerTheory.BorderedNice.eventually_exists_apply_eq`: the value is taken.
-/

open Set Filter Topology Metric Complex

noncomputable section

namespace FloerTheory.BorderedNice

/-- **The value is taken.** -/
theorem eventually_exists_apply_eq {ι : Type*} {l : Filter ι} {f : ι → ℂ → ℂ} {f₀ : ℂ → ℂ}
    {U : Set ℂ} (hf : ∀ i, ContDiffOn ℝ 2 (f i) U)
    (hA : ∀ i, ∀ z ∈ U, ‖fderiv ℝ (f i) z I - I * fderiv ℝ (f i) z 1‖ ≤
      1 / 4 * ‖fderiv ℝ (f i) z 1‖)
    {ζ : ℂ} {r : ℝ} (hr : 0 < r) (hsub : closedBall ζ r ⊆ U)
    (hlim : TendstoUniformlyOn f f₀ l (closedBall ζ r)) (hc₀ : ContinuousOn f₀ (closedBall ζ r))
    {c : ℂ} (hζ : f₀ ζ = c) (hne : ∀ z ∈ sphere ζ r, f₀ z ≠ c) :
    ∀ᶠ i in l, ∃ z ∈ ball ζ r, f i z = c := by
  obtain ⟨m, hm, hmle⟩ : ∃ m > 0, ∀ z ∈ sphere ζ r, m ≤ ‖f₀ z - c‖ := by
    obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere ζ r).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 hr.le)
      ((hc₀.mono sphere_subset_closedBall).sub (continuousOn_const (c := c))).norm
    exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (hne z₀ hz₀)), fun z hz => hmin hz⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hlim (m / 4) (by positivity)] with i hi
  by_contra! hno
  set d := f i ζ - c
  have hd : d ≠ 0 := sub_ne_zero.2 (hno ζ (mem_ball_self hr))
  have hdm : ‖d‖ < m / 4 := by
    have := hi ζ (mem_closedBall_self hr.le)
    rwa [hζ, dist_comm, dist_eq_norm] at this
  set θ : ℂ := d / ‖d‖
  have hθ : ‖θ‖ = 1 := by simp [θ, hd]
  have hsphere : ∀ z ∈ sphere ζ r, m / 2 ≤ ‖f i z - c‖ := fun z hz => by
    have h1 := hi z (sphere_subset_closedBall hz)
    rw [dist_eq_norm] at h1
    linarith [hmle z hz, norm_sub_le_norm_sub_add_norm_sub (f₀ z) (f i z) c]
  have hne' : ∀ z ∈ closedBall ζ r, f i z - c ≠ 0 := fun z hz => by
    rcases (mem_closedBall.1 hz).lt_or_eq with h | h
    · exact sub_ne_zero.2 (hno z (mem_ball.2 h))
    · exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hsphere z (mem_sphere.2 h)))
  set h : ℂ → ℂ := fun z => θ * (f i z - c)⁻¹
  have hfb : ContDiffOn ℝ 2 (f i) (ball ζ r) := (hf i).mono (ball_subset_closedBall.trans hsub)
  have hh : ContDiffOn ℝ 2 h (ball ζ r) := contDiffOn_const.mul
    ((hfb.sub contDiffOn_const).inv fun z hz => hne' z (ball_subset_closedBall hz))
  have hhc : ContinuousOn (fun z => (h z).re) (closedBall ζ r) :=
    continuous_re.comp_continuousOn
      (continuousOn_const.mul ((((hf i).continuousOn.mono hsub).sub continuousOn_const).inv₀ hne'))
  have hhA : ∀ z ∈ ball ζ r,
      ‖fderiv ℝ h z I - I * fderiv ℝ h z 1‖ ≤ 1 / 4 * ‖fderiv ℝ h z 1‖ := fun z hz => by
    have hne'' := hne' z (ball_subset_closedBall hz)
    have h1 : HasFDerivAt (f i) (fderiv ℝ (f i) z) z :=
      ((hfb.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt two_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt h _ z :=
      (((hasDerivAt_inv hne'').hasFDerivAt.restrictScalars ℝ).comp z (h1.sub_const c)).const_mul θ
    rw [h2.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul]
    set e := -((f i z - c) ^ 2)⁻¹
    rw [show θ * (fderiv ℝ (f i) z I * e) - I * (θ * (fderiv ℝ (f i) z 1 * e)) =
      (θ * e) * (fderiv ℝ (f i) z I - I * fderiv ℝ (f i) z 1) by ring,
      show θ * (fderiv ℝ (f i) z 1 * e) = (θ * e) * fderiv ℝ (f i) z 1 by ring,
      norm_mul, norm_mul (θ * e) (fderiv ℝ (f i) z 1), ← mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hA i z (hsub (ball_subset_closedBall hz))) (norm_nonneg _)
  have hle : ∀ z ∈ sphere ζ r, (h z).re ≤ 2 / m := fun z hz => by
    refine (re_le_norm _).trans ?_
    simp only [h, norm_mul, hθ, one_mul, norm_inv]
    exact (inv_anti₀ (by positivity) (hsphere z hz)).trans_eq (inv_div m 2)
  have hmax := re_le_of_compact isOpen_ball (convex_ball ζ r).isPreconnected hh hhA (s := 1)
    (M := 2 / m) (.inl rfl) (fun M' hM => ?_) (fun M' hM => ?_) (mem_ball_self hr)
  · have hval : (h ζ).re = ‖d‖⁻¹ := by
      have hd' : (‖d‖ : ℂ) ≠ 0 := by simpa using hd
      have : h ζ = ((‖d‖⁻¹ : ℝ) : ℂ) := by
        show d / ‖d‖ * d⁻¹ = _
        push_cast
        field_simp
      rw [this, ofReal_re]
    rw [one_mul, hval] at hmax
    have h3 : (m / 4)⁻¹ < ‖d‖⁻¹ := (inv_lt_inv₀ (by positivity) (norm_pos_iff.2 hd)).2 hdm
    rw [inv_div] at h3
    linarith [div_lt_div_of_pos_right (show (2 : ℝ) < 4 by norm_num) hm]
  · obtain ⟨z₀, hz₀⟩ := (NormedSpace.sphere_nonempty (x := ζ)).2 hr.le
    have hcl : z₀ ∈ closure (ball ζ r) :=
      (closure_ball ζ hr.ne').symm ▸ sphere_subset_closedBall hz₀
    have : (𝓝[ball ζ r] z₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    obtain ⟨y, hy, hlt⟩ := ((eventually_mem_nhdsWithin (s := ball ζ r)).and
      (((hhc z₀ (sphere_subset_closedBall hz₀)).mono ball_subset_closedBall).eventually
        (eventually_lt_nhds ((hle z₀ hz₀).trans_lt hM)))).exists
    exact ⟨y, hy, by rwa [one_mul]⟩
  · refine ⟨closedBall ζ r ∩ (fun z => (h z).re) ⁻¹' Ici M', fun y hy => ?_,
      (isCompact_closedBall ζ r).of_isClosed_subset
        (hhc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici) inter_subset_left,
      fun y hy h' => ⟨ball_subset_closedBall hy, by simpa using h'.le⟩⟩
    rcases (mem_closedBall.1 hy.1).lt_or_eq with h' | h'
    · exact mem_ball.2 h'
    · exact absurd (hy.2 : M' ≤ (h y).re)
        (not_le.2 ((hle y (mem_sphere.2 h')).trans_lt hM))

end FloerTheory.BorderedNice
