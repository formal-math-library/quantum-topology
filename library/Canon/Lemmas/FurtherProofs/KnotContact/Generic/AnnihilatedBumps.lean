/-
Functionals that annihilate bumps of a field.
-/
import Canon.Lemmas.FloerAnalysis.TR.DualBound
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Functionals that annihilate bumps of a field

If a functional on test maps has a continuous density and annihilates small bumps of a field near a
point, the density vanishes on the field there.  So, when the functional annihilates
`ξ_s + a ξ_t + B ξ` for test maps `ξ`, the density vanishes on `w_s + a w_t + B w` for every field
`w` such that it vanishes on `w` and `a w`.

## Main results

* `FloerAnalysis.density_apply_eq_zero`: fields of which the bumps are annihilated.
* `FloerAnalysis.density_apply_linearised`: the linearised equation.
-/

open Set Filter Topology MeasureTheory Metric

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set ℂ}
  {l : continuousTests E Ω →ₗ[ℝ] ℝ}

/-- The density of a functional is not positive on a field of which the functional annihilates
bumps. -/
theorem density_apply_nonpos {z₁ : ℂ} {r : ℝ} (hrΩ : closedBall z₁ r ⊆ Ω) {η : ℂ → E →L[ℝ] ℝ}
    (hη : ContinuousOn η (closedBall z₁ r))
    (hrep : ∀ f : continuousTests E Ω, tsupport (f : ℂ → E) ⊆ closedBall z₁ r →
      l f = ∫ z, η z ((f : ℂ → E) z)) {z : ℂ} (hz : z ∈ ball z₁ r) {w : ℂ → E}
    (hwc : ContinuousAt w z)
    (hw : ∀ W ∈ 𝓝 z, ∃ β : ℂ → ℝ, (∀ y, 0 ≤ β y) ∧ 0 < β z ∧ Continuous (fun y => β y • w y) ∧
      HasCompactSupport (fun y => β y • w y) ∧ tsupport (fun y => β y • w y) ⊆ W ∧
      ∀ f : continuousTests E Ω, (f : ℂ → E) = (fun y => β y • w y) → l f = 0) :
    η z (w z) ≤ 0 := by
  by_contra! hv
  have hηw : ContinuousAt (fun y => η y (w y)) z :=
    (hη.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hz)
      ball_subset_closedBall)).clm_apply hwc
  obtain ⟨W, hWsub, hWo, hzW⟩ := _root_.mem_nhds_iff.1 (inter_mem (isOpen_ball.mem_nhds hz)
    (hηw.preimage_mem_nhds (Ioi_mem_nhds hv)))
  obtain ⟨β, hβ, hβz, hc, hcs, hts, h0⟩ := hw W (hWo.mem_nhds hzW)
  set f : ℂ → E := fun y => β y • w y with hfdef
  have hfr : tsupport f ⊆ closedBall z₁ r :=
    hts.trans (hWsub.trans (inter_subset_left.trans ball_subset_closedBall))
  have hmem : f ∈ continuousTests E Ω := ⟨hc, hcs, hfr.trans hrΩ⟩
  have hzero := h0 ⟨f, hmem⟩ rfl
  rw [hrep ⟨f, hmem⟩ hfr] at hzero
  have hFc : Continuous fun y => η y (f y) := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ ball z₁ r
    · exact (hη.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hy)
        ball_subset_closedBall)).clm_apply hc.continuousAt
    · refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds
        fun h => hy (hWsub (hts h)).1] with x hx
      simp [image_eq_zero_of_notMem_tsupport hx]
  have hpos : 0 < ∫ y, η y (f y) := by
    refine hFc.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.intro hcs fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
      (fun y => ?_) (x := z) ?_
    · by_cases hy : y ∈ tsupport f
      · simp only [hfdef, map_smul, smul_eq_mul, Pi.zero_apply]
        exact mul_nonneg (hβ y) (le_of_lt (hWsub (hts hy)).2)
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · simp only [hfdef, map_smul, smul_eq_mul]
      exact (mul_pos hβz hv).ne'
  linarith

/-- The density of a functional vanishes on a field of which the functional annihilates bumps. -/
theorem density_apply_eq_zero {z₁ : ℂ} {r : ℝ} (hrΩ : closedBall z₁ r ⊆ Ω) {η : ℂ → E →L[ℝ] ℝ}
    (hη : ContinuousOn η (closedBall z₁ r))
    (hrep : ∀ f : continuousTests E Ω, tsupport (f : ℂ → E) ⊆ closedBall z₁ r →
      l f = ∫ z, η z ((f : ℂ → E) z)) {z : ℂ} (hz : z ∈ ball z₁ r) {w : ℂ → E}
    (hwc : ContinuousAt w z)
    (hw : ∀ W ∈ 𝓝 z, ∃ β : ℂ → ℝ, (∀ y, 0 ≤ β y) ∧ 0 < β z ∧ Continuous (fun y => β y • w y) ∧
      HasCompactSupport (fun y => β y • w y) ∧ tsupport (fun y => β y • w y) ⊆ W ∧
      ∀ f : continuousTests E Ω, (f : ℂ → E) = (fun y => β y • w y) → l f = 0) :
    η z (w z) = 0 := by
  refine (density_apply_nonpos hrΩ hη hrep hz hwc hw).antisymm ?_
  refine neg_nonpos.1 (density_apply_nonpos (l := -l) (η := -η) hrΩ hη.neg (fun f hf => ?_) hz hwc
    fun W hW => ?_)
  · rw [LinearMap.neg_apply, hrep f hf, ← integral_neg]
    rfl
  · obtain ⟨β, h1, h2, h3, h4, h5, h6⟩ := hw W hW
    exact ⟨β, h1, h2, h3, h4, h5, fun f hf => by rw [LinearMap.neg_apply, h6 f hf, neg_zero]⟩

/-- **The density of a functional that annihilates the linearised equation** vanishes on this
equation for a field `w`, if it vanishes on `w` and `a w`. -/
theorem density_apply_linearised (hΩ : IsOpen Ω) {a B : ℂ → E →L[ℝ] E} (ha : ContinuousOn a Ω)
    (hB : ContinuousOn B Ω)
    (hker : ∀ ξ : ℂ → E, ContDiff ℝ 1 ξ → HasCompactSupport ξ → tsupport ξ ⊆ Ω →
      ∀ f : continuousTests E Ω, (∀ z, (f : ℂ → E) z =
        fderiv ℝ ξ z 1 + a z (fderiv ℝ ξ z Complex.I) + B z (ξ z)) → l f = 0)
    {z₁ : ℂ} {r : ℝ} (hrΩ : closedBall z₁ r ⊆ Ω) {η : ℂ → E →L[ℝ] ℝ}
    (hη : ContinuousOn η (closedBall z₁ r))
    (hrep : ∀ f : continuousTests E Ω, tsupport (f : ℂ → E) ⊆ closedBall z₁ r →
      l f = ∫ z, η z ((f : ℂ → E) z)) {w : ℂ → E} (hw : ContDiffOn ℝ 1 w Ω) {O : Set ℂ}
    (hO : IsOpen O) (hOr : O ⊆ ball z₁ r)
    (h0 : ∀ z ∈ O, η z (w z) = 0 ∧ η z (a z (w z)) = 0) {y : ℂ} (hy : y ∈ O) :
    η y (fderiv ℝ w y 1 + a y (fderiv ℝ w y Complex.I) + B y (w y)) = 0 := by
  have hOΩ : O ⊆ Ω := hOr.trans (ball_subset_closedBall.trans hrΩ)
  have hw' := hw.continuousOn_fderiv_of_isOpen hΩ le_rfl
  set D : ℂ → E := fun z => fderiv ℝ w z 1 + a z (fderiv ℝ w z Complex.I) + B z (w z) with hDdef
  have hD : ContinuousOn D Ω := ((hw'.clm_apply continuousOn_const).add (ha.clm_apply
    (hw'.clm_apply continuousOn_const))).add (hB.clm_apply hw.continuousOn)
  refine density_apply_eq_zero hrΩ hη hrep (hOr hy) (w := D)
    (hD.continuousAt (hΩ.mem_nhds (hOΩ hy))) fun W hW => ?_
  obtain ⟨β, hβs, hβc, hβ, hβr, hβy⟩ := exists_contDiff_tsupport_subset (n := 1)
    (inter_mem hW (hO.mem_nhds hy))
  have hβO : tsupport β ⊆ O := hβs.trans inter_subset_right
  have hβΩ : tsupport β ⊆ Ω := hβO.trans hOΩ
  have hmem : ∀ γ : ℂ → ℝ, Continuous γ → tsupport γ ⊆ tsupport β → ∀ f : ℂ → E,
      ContinuousOn f Ω → (fun z => γ z • f z) ∈ continuousTests E Ω :=
    fun γ hγ hγβ f hf => ⟨continuous_of_tsupport fun x hx => hγ.continuousAt.smul
      (hf.continuousAt (hΩ.mem_nhds (hβΩ (hγβ (tsupport_smul_subset_left _ _ hx))))),
      HasCompactSupport.smul_right (hβc.of_isClosed_subset (isClosed_tsupport γ) hγβ),
      (tsupport_smul_subset_left _ _).trans (hγβ.trans hβΩ)⟩
  have hzero : ∀ γ (hγ : Continuous γ) (hγβ : tsupport γ ⊆ tsupport β) f (hf : ContinuousOn f Ω),
      (∀ z ∈ O, η z (f z) = 0) → l ⟨_, hmem γ hγ hγβ f hf⟩ = 0 := fun γ hγ hγβ f hf hf0 => by
    rw [hrep _ (((tsupport_smul_subset_left γ f).trans hγβ).trans
      (hβO.trans (hOr.trans ball_subset_closedBall)))]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport γ
    · simp [hf0 z (hβO (hγβ hz))]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hd (c : ℂ) : Continuous fun z => fderiv ℝ β z c :=
    (hβ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hds (c : ℂ) : tsupport (fun z => fderiv ℝ β z c) ⊆ tsupport β :=
    tsupport_fderiv_apply_subset ℝ c
  set ξ : ℂ → E := fun z => β z • w z with hξdef
  have hξ0 : ∀ z ∉ tsupport β, ξ =ᶠ[𝓝 z] 0 := fun z hz => by
    filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds hz] with x hx
    simp [hξdef, image_eq_zero_of_notMem_tsupport hx]
  have hwd : ∀ z ∈ tsupport β, ContDiffAt ℝ 1 w z := fun z hz =>
    hw.contDiffAt (hΩ.mem_nhds (hβΩ hz))
  have hξ : ContDiff ℝ 1 ξ := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ tsupport β
    · exact hβ.contDiffAt.smul (hwd z hz)
    · exact contDiffAt_const.congr_of_eventuallyEq (hξ0 z hz)
  have hm := hmem β hβ.continuous subset_rfl D hD
  have haw := ha.clm_apply hw.continuousOn
  have hsum := hker ξ hξ hβc.smul_right ((tsupport_smul_subset_left _ _).trans hβΩ)
    (⟨_, hm⟩ + ⟨_, hmem _ (hd 1) (hds 1) w hw.continuousOn⟩ +
      ⟨_, hmem _ (hd Complex.I) (hds Complex.I) _ haw⟩) fun z => by
        change β z • D z + fderiv ℝ β z 1 • w z + fderiv ℝ β z Complex.I • a z (w z) = _
        by_cases hz : z ∈ tsupport β
        · rw [hξdef, fderiv_fun_smul (hβ.differentiable one_ne_zero z)
            ((hwd z hz).differentiableAt one_ne_zero)]
          simp [hDdef]
          module
        · rw [(hξ0 z hz).fderiv_eq]
          simp [hξdef, fderiv_of_notMem_tsupport ℝ hz, image_eq_zero_of_notMem_tsupport hz]
  rw [map_add, map_add, hzero _ (hd 1) (hds 1) w hw.continuousOn fun z hz => (h0 z hz).1,
    hzero _ (hd Complex.I) (hds Complex.I) _ haw fun z hz => (h0 z hz).2, add_zero,
    add_zero] at hsum
  refine ⟨β, fun z => (hβr (mem_range_self z)).1, hβy ▸ one_pos, hm.1, hm.2.1,
    (tsupport_smul_subset_left _ _).trans (hβs.trans inter_subset_left), fun f hf => ?_⟩
  rw [← hsum]
  exact congrArg l (Subtype.ext hf)

end FloerAnalysis
