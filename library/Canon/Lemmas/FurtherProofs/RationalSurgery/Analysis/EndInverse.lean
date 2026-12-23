/-
Right inverses at the two ends of a segment, glued to one increasing change of parameter.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Analysis.ImplicitSmooth
import Canon.Lemmas.FurtherProofs.RationalSurgery.Analysis.ReparamGluing

/-!
# Changes of parameter which invert two functions at the ends of a segment

* `MonotoneInterpolation.exists_contDiff_rightInverse_of_nonneg`: a smooth function `ρ` with
  `ρ 0 = 0`, nonnegative on a segment `[0, η]` and with nonzero derivative at `0`, has a smooth
  right inverse with positive derivative at `0`, with values in `[0, η]` on a segment `[0, ε]`.
* `MonotoneInterpolation.exists_contDiff_deriv_pos_rightInverse_ends`: two such functions are
  inverted by one smooth increasing function `θ` with `θ 0 = 0` and `θ 1 = 1`, the first near
  `0` and the second, read from the end `1` backwards, near `1`.
-/

open Set Filter
open scoped ContDiff Topology

namespace FurtherProofs.RationalSurgery.MonotoneInterpolation

/-- A function with positive derivative at `0` and value `0` there is positive at the small
positive numbers. -/
theorem eventually_pos_of_deriv_pos {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0) (h0 : f 0 = 0)
    (hd : 0 < deriv f 0) : ∀ᶠ σ in 𝓝[>] (0 : ℝ), 0 < f σ := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 hf.hasDerivAt
  have h2 : ∀ᶠ σ in 𝓝[>] (0 : ℝ), 0 < slope f 0 σ :=
    (h1.mono_left (nhdsWithin_mono _ fun x (hx : 0 < x) => hx.ne')).eventually
      (lt_mem_nhds hd)
  filter_upwards [h2, self_mem_nhdsWithin] with σ hσ hσ0
  rw [slope_def_field, h0, sub_zero, sub_zero] at hσ
  exact (div_pos_iff_of_pos_right hσ0).1 hσ

/-- **A right inverse at the end of a segment.**  Let `ρ` be a smooth function with `ρ 0 = 0`
which is nonnegative on `[0, η]` and has nonzero derivative at `0`.  Then there is a smooth
function `lam` with `lam 0 = 0` and positive derivative at `0` which on a segment `[0, ε]` has
values in `[0, η]` and is a right inverse of `ρ`. -/
theorem exists_contDiff_rightInverse_of_nonneg {ρ : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hρ : ContDiff ℝ ∞ ρ) (h0 : ρ 0 = 0) (hn : ∀ σ ∈ Icc 0 η, 0 ≤ ρ σ) (hd : deriv ρ 0 ≠ 0) :
    ∃ (lam : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ ContDiff ℝ ∞ lam ∧ lam 0 = 0 ∧ 0 < deriv lam 0 ∧
      ∀ σ ∈ Icc 0 ε, lam σ ∈ Icc 0 η ∧ ρ (lam σ) = σ := by
  have hρd : DifferentiableAt ℝ ρ 0 := (hρ.differentiable (by simp)).differentiableAt
  -- the derivative of `ρ` at `0` is positive
  have hd' : 0 < deriv ρ 0 := by
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · exfalso
      have h1 := eventually_pos_of_deriv_pos (f := fun σ => -ρ σ) hρd.neg (by simp [h0])
        (by rw [deriv.fun_neg]; linarith)
      obtain ⟨σ, hσ, hσ'⟩ := (h1.and (Ioc_mem_nhdsGT hη)).exists
      linarith [hn σ ⟨hσ'.1.le, hσ'.2⟩]
    · exact hpos
  -- the implicit function
  have hΦ : ContDiff ℝ ∞ fun q : ℝ × ℝ => ρ q.2 - q.1 :=
    (hρ.comp contDiff_snd).sub contDiff_fst
  obtain ⟨ψ, ε, δ, hε, hδ, hδη, hψ, hψ0, hsol⟩ := ParametricMorse.exists_contDiff_implicit hΦ
    (p₀ := (0 : ℝ)) (y₀ := 0) (by simp [h0]) (by simpa using hd) hη
  have hψd : DifferentiableAt ℝ ψ 0 := (hψ.differentiable (by simp)).differentiableAt
  have hinv : ∀ σ, |σ| < ε → ρ (ψ σ) = σ := fun σ hσ => by
    have h1 := (hsol σ (by rwa [Real.dist_eq, sub_zero])).2.1
    simp only at h1
    linarith
  -- its derivative at `0` is positive
  have hψd' : 0 < deriv ψ 0 := by
    have h1 : HasDerivAt (fun σ => ρ (ψ σ)) (deriv ρ (ψ 0) * deriv ψ 0) 0 :=
      (hρ.differentiable (by simp) (ψ 0)).hasDerivAt.comp 0 hψd.hasDerivAt
    have h2 : (fun σ => ρ (ψ σ)) =ᶠ[𝓝 0] id := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with σ hσ
      exact hinv σ (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hσ)
    have h3 := (h1.congr_of_eventuallyEq h2.symm).unique (hasDerivAt_id 0)
    rw [hψ0] at h3
    by_contra hcon
    nlinarith [not_lt.1 hcon]
  -- the solution is positive and small on a short segment
  have h4 := eventually_pos_of_deriv_pos hψd hψ0 hψd'
  have h5 : ∀ᶠ σ in 𝓝[>] (0 : ℝ), |σ| < ε := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hε)] with σ hσ
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hσ
  obtain ⟨ε', hε', hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (h4.and h5)
  refine ⟨ψ, ε', hε', hψ, hψ0, hψd', fun σ hσ => ?_⟩
  rcases hσ.1.eq_or_lt with rfl | hpos
  · rw [hψ0]
    exact ⟨⟨le_rfl, hη.le⟩, h0⟩
  · obtain ⟨h6, h7⟩ := hsub ⟨hpos, hσ.2⟩
    have h8 := (hsol σ (by rwa [Real.dist_eq, sub_zero])).1
    rw [sub_zero] at h8
    exact ⟨⟨h6.le, by linarith [(abs_lt.1 h8).2]⟩, hinv σ h7⟩

/-- **One change of parameter inverting two functions at the ends.**  Let `ρ₀` and `ρ₁` be
smooth functions vanishing at `0`, nonnegative on `[0, η]`, with nonzero derivatives at `0`.
Then there is a smooth function `θ` with everywhere positive derivative, `θ 0 = 0` and
`θ 1 = 1`, such that near `0` it has values in `[0, η]` and is a right inverse of `ρ₀`, and the
same holds near `1` for `ρ₁` and `θ` read backwards from `1`, that is for
`σ ↦ 1 - θ (1 - σ)`. -/
theorem exists_contDiff_deriv_pos_rightInverse_ends {ρ₀ ρ₁ : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hρ₀ : ContDiff ℝ ∞ ρ₀) (hρ₁ : ContDiff ℝ ∞ ρ₁) (h₀ : ρ₀ 0 = 0) (h₁ : ρ₁ 0 = 0)
    (hn₀ : ∀ σ ∈ Icc 0 η, 0 ≤ ρ₀ σ) (hn₁ : ∀ σ ∈ Icc 0 η, 0 ≤ ρ₁ σ)
    (hd₀ : deriv ρ₀ 0 ≠ 0) (hd₁ : deriv ρ₁ 0 ≠ 0) :
    ∃ (θ : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧ θ 0 = 0 ∧
      θ 1 = 1 ∧ ∀ σ ∈ Icc 0 ε, θ σ ∈ Icc 0 η ∧ ρ₀ (θ σ) = σ ∧
        1 - θ (1 - σ) ∈ Icc 0 η ∧ ρ₁ (1 - θ (1 - σ)) = σ := by
  obtain ⟨l₀, ε₀, hε₀, hl₀, hl₀0, hl₀d, hl₀inv⟩ :=
    exists_contDiff_rightInverse_of_nonneg hη hρ₀ h₀ hn₀ hd₀
  obtain ⟨l₁, ε₁, hε₁, hl₁, hl₁0, hl₁d, hl₁inv⟩ :=
    exists_contDiff_rightInverse_of_nonneg hη hρ₁ h₁ hn₁ hd₁
  have hψ₁ : ContDiff ℝ ∞ fun σ : ℝ => 1 - l₁ (1 - σ) :=
    contDiff_const.sub (hl₁.comp (contDiff_const.sub contDiff_id))
  have hψ₁d : deriv (fun σ : ℝ => 1 - l₁ (1 - σ)) 1 = deriv l₁ 0 := by
    have h1 : HasDerivAt (fun σ : ℝ => 1 - σ) (-1) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_sub 1
    have h2 : HasDerivAt l₁ (deriv l₁ 0) ((fun σ : ℝ => 1 - σ) 1) := by
      simp only [sub_self]
      exact (hl₁.differentiable (by simp) 0).hasDerivAt
    have h3 := (h2.comp 1 h1).const_sub 1
    simpa using h3.deriv
  obtain ⟨θ, hθ, hθd, hθ0, hθ1⟩ := exists_contDiff_deriv_pos_between zero_lt_one
    (ψ₀ := l₀) (ψ₁ := fun σ : ℝ => 1 - l₁ (1 - σ))
    (Eventually.of_forall fun t => hl₀.contDiffAt) (Eventually.of_forall fun t => hψ₁.contDiffAt)
    (by simp [hl₀0, hl₁0]) hl₀d (by rw [hψ₁d]; exact hl₁d)
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.eventually_nhds_iff.1 hθ0
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.1 hθ1
  refine ⟨θ, min (min ε₀ ε₁) (min (r₀ / 2) (r₁ / 2)), by positivity, hθ, hθd, ?_, ?_,
    fun σ hσ => ?_⟩
  · rw [hθ0.self_of_nhds, hl₀0]
  · rw [hθ1.self_of_nhds]
    simp [hl₁0]
  · have hσ₀ : σ ∈ Icc 0 ε₀ := ⟨hσ.1, hσ.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hσ₁ : σ ∈ Icc 0 ε₁ := ⟨hσ.1, hσ.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
    have hσr₀ : σ < r₀ := by
      have := hσ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hσr₁ : σ < r₁ := by
      have := hσ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    have e₀ : θ σ = l₀ σ := hball₀ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hσ.1]; exact hσr₀)
    have e₁ : θ (1 - σ) = 1 - l₁ (1 - (1 - σ)) :=
      hball₁ (by rw [Real.dist_eq, show 1 - σ - 1 = -σ by ring, abs_neg, abs_of_nonneg hσ.1]
                 exact hσr₁)
    rw [sub_sub_cancel] at e₁
    rw [e₀, e₁, sub_sub_cancel]
    exact ⟨(hl₀inv σ hσ₀).1, (hl₀inv σ hσ₀).2, (hl₁inv σ hσ₁).1, (hl₁inv σ hσ₁).2⟩

end FurtherProofs.RationalSurgery.MonotoneInterpolation
