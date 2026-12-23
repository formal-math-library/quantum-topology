/-
The flow that stretches a coordinate disc of a Riemann surface.
-/
import Canon.Geometry.Manifold.RiemannSurface.Moduli
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram
import Canon.Lemmas.FloerAnalysis.Stab.SupportedDiffeo

/-!
# The stretch of a disc

The flow of a radial field on a coordinate disc of a Riemann surface: a one-parameter group of
diffeomorphisms that shrinks a smaller disc by the exponential factor, is the identity outside a
larger one, and multiplies the coordinate of every point by a positive number that depends on its
absolute value.

## Main results

* `FurtherProofs.FloerNaturality.exists_planeStretch`: the flow on the plane.
* `FurtherProofs.FloerNaturality.exists_discFamily`: from the plane to the surface.
* `FurtherProofs.FloerNaturality.exists_stretchFlow`: the flow on the surface.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **The stretch of a disc of the plane.** -/
theorem exists_planeStretch {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ (F : ℝ → ℂ → ℂ) (r : ℝ → ℝ → ℝ), ContDiff ℝ ∞ (fun p : ℝ × ℂ => F p.1 p.2) ∧
      (∀ z, F 0 z = z) ∧ (∀ s t z, F (s + t) z = F s (F t z)) ∧ (∀ t z, b ≤ ‖z‖ → F t z = z) ∧
      (∀ t ρ, 0 < r t ρ) ∧ (∀ t z, F t z = r t ‖z‖ * z) ∧
      ∀ t z, 0 ≤ t → ‖z‖ < a → F t z = Real.exp (-t) * z := by
  have hba : 0 < b ^ 2 - a ^ 2 := by nlinarith
  set χ : ℂ → ℝ := fun z => Real.smoothTransition ((b ^ 2 - ‖z‖ ^ 2) / (b ^ 2 - a ^ 2)) with hχ
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  have hχ1 : ∀ z, ‖z‖ ≤ a → χ z = 1 := fun z hz => Real.smoothTransition.one_of_one_le
    ((one_le_div hba).2 (by nlinarith [norm_nonneg z]))
  have hχ0 : ∀ z, b ≤ ‖z‖ → χ z = 0 := fun z hz => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg z]) hba.le)
  set w : ℂ → ℂ := fun z => -(χ z) • z with hw
  have hws : ContDiff ℝ ∞ w := hχs.neg.smul contDiff_id
  have hwc : HasCompactSupport w := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℂ) b) fun z hz => by
      rw [mem_closedBall_zero_iff]
      by_contra h
      exact hz (by simp [hw, hχ0 z (not_le.1 h).le])
  obtain ⟨Θ, hΘ, h0, hd, hadd, hfix⟩ := SmoothFlow.exists_contDiff_flow hws hwc
  -- the factor
  have hΘt : ∀ z, Continuous fun s => χ (Θ s z) := fun z => hχs.continuous.comp
    (hΘ.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, z)))
  set h : ℝ → ℂ → ℝ := fun t z => ∫ s in (0 : ℝ)..t, χ (Θ s z) with hh
  have hhd : ∀ t z, HasDerivAt (fun t => h t z) (χ (Θ t z)) t := fun t z =>
    intervalIntegral.integral_hasDerivAt_right ((hΘt z).intervalIntegrable _ _)
      ((hΘt z).stronglyMeasurableAtFilter _ _) (hΘt z).continuousAt
  have hfac : ∀ t z, Θ t z = Real.exp (-h t z) • z := fun t z => by
    have hg : ∀ s, HasDerivAt (fun s => Real.exp (h s z) • Θ s z) 0 s := fun s => by
      refine ((hhd s z).exp.smul (hd s z)).congr_deriv ?_
      simp only [hw, smul_smul, ← add_smul]
      convert zero_smul ℝ _ using 2
      ring
    have hc := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
      (fun s => (hg s).deriv) t 0
    have hz : h 0 z = 0 := intervalIntegral.integral_same
    rw [h0, hz, Real.exp_zero, one_smul] at hc
    rw [Real.exp_neg, eq_inv_smul_iff₀ (Real.exp_pos _).ne', hc]
  -- the factor depends on the absolute value
  obtain ⟨K, -, hK, -⟩ := SmoothFlow.exists_lipschitzWith_bound (hws.of_le (by simp)) hwc
  have hrot : ∀ u : ℂ, ‖u‖ = 1 → ∀ t z, Θ t (u * z) = u * Θ t z := fun u hu t z => by
    refine congrFun (ODE_solution_unique_univ (v := fun _ => w) (s := fun _ => univ) (t₀ := 0)
      (f := fun t => Θ t (u * z)) (g := fun t => u * Θ t z) (fun _ => hK.lipschitzOnWith)
      (fun t => ⟨hd t _, mem_univ _⟩) (fun t => ⟨?_, mem_univ _⟩) (by simp only [h0])) t
    refine ((hd t z).const_mul u).congr_deriv ?_
    simp only [hw, hχ, norm_mul, hu, one_mul, Complex.real_smul]
    ring
  have hr : ∀ t z, z ≠ 0 → h t z = h t (‖z‖ : ℂ) := fun t z hz => by
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hu : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]
    have := hrot _ hu s (‖z‖ : ℂ)
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))] at this
    simp only [hχ, this, norm_mul, hu, one_mul]
  refine ⟨Θ, fun t ρ => Real.exp (-h t (ρ : ℂ)), hΘ, h0, hadd,
    fun t z hz => hfix t z (by simp [hw, hχ0 z hz]), fun t ρ => Real.exp_pos _, fun t z => ?_,
    fun t z ht hz => ?_⟩
  · rcases eq_or_ne z 0 with rfl | hz
    · rw [hfac, smul_zero, mul_zero]
    · rw [hfac, hr t z hz, Complex.real_smul]
  · have h1 : ∀ s ∈ uIcc 0 t, χ (Θ s z) = 1 := fun s hs => by
      rw [uIcc_of_le ht] at hs
      refine hχ1 _ ?_
      rw [hfac, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2
        (neg_nonpos.2 (intervalIntegral.integral_nonneg hs.1 fun _ _ => ?_)))).trans hz.le
      exact Real.smoothTransition.nonneg _
    have h2 : h t z = t := by
      rw [hh]
      simp only
      rw [intervalIntegral.integral_congr h1]
      simp
    rw [hfac, h2, Complex.real_smul]

/-- The maps of a smooth flow on the plane are diffeomorphisms that preserve orientation. -/
theorem isOrientedDiffeo_flow {F : ℝ → ℂ → ℂ} (hF : ContDiff ℝ ∞ fun p : ℝ × ℂ => F p.1 p.2)
    (h0 : ∀ z, F 0 z = z) (hadd : ∀ s t z, F (s + t) z = F s (F t z)) (t : ℝ) :
    ∃ G : ℂ ≃ₜ ℂ, PlaneDiffeo.IsOrientedDiffeo G ∧ ∀ z, G z = F t z := by
  have hs : ∀ t, ContDiff ℝ ∞ (F t) := fun t => hF.comp (contDiff_const.prodMk contDiff_id)
  have hinv : ∀ t z, F (-t) (F t z) = z := fun t z => by rw [← hadd, neg_add_cancel, h0]
  refine ⟨⟨⟨F t, F (-t), hinv t, fun z => by simpa using hinv (-t) z⟩, (hs t).continuous,
    (hs (-t)).continuous⟩, ⟨hs t, hs (-t), fun z => ?_⟩, fun _ => rfl⟩
  have hd : ∀ s, fderiv ℝ (F s) z =
      (fderiv ℝ (fun p : ℝ × ℂ => F p.1 p.2) (s, z)).comp (.inr ℝ ℝ ℂ) := fun s =>
    ((hF.differentiable (by simp) (s, z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right s z)).fderiv
  have hc : Continuous fun s => (fderiv ℝ (F s) z).det := by
    simp only [hd]
    exact ContinuousLinearMap.continuous_det.comp (((hF.continuous_fderiv (by simp)).comp
      (by fun_prop : Continuous fun s : ℝ => (s, z))).clm_comp continuous_const)
  have hne : ∀ s, (fderiv ℝ (F s) z).det ≠ 0 := fun s h => by
    have h1 := (((hs (-s)).differentiable (by simp)) (F s z)).hasFDerivAt.comp z
      (((hs s).differentiable (by simp)) z).hasFDerivAt
    have h2 := h1.unique ((hasFDerivAt_id z).congr_of_eventuallyEq (.of_forall (hinv s)))
    have h3 := congrArg ContinuousLinearMap.det h2
    rw [show ((fderiv ℝ (F (-s)) (F s z)).comp (fderiv ℝ (F s) z)).det =
      (fderiv ℝ (F (-s)) (F s z)).det * (fderiv ℝ (F s) z).det from LinearMap.det_comp _ _, h,
      mul_zero] at h3
    exact zero_ne_one (h3.trans (LinearMap.det_id (M := ℂ)))
  have h00 : 0 < (fderiv ℝ (F 0) z).det := by
    rw [show F 0 = id from funext h0, fderiv_id]
    exact one_pos.trans_eq (LinearMap.det_id (M := ℂ)).symm
  by_contra hneg
  obtain ⟨s, -, hs0⟩ := intermediate_value_uIcc (a := 0) (b := t) hc.continuousOn
    (mem_uIcc.2 (Or.inr ⟨not_lt.1 hneg, h00.le⟩))
  exact hne s hs0

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **A smooth family of diffeomorphisms of the plane** that are the identity off a disc acts on a
coordinate disc of a Riemann surface. -/
theorem exists_discFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℂ → ℂ}
    (hF : ContDiff ℝ ∞ fun p : E × ℂ => F p.1 p.2)
    (hG : ∀ t, ∃ G : ℂ ≃ₜ ℂ, PlaneDiffeo.IsOrientedDiffeo G ∧ ∀ z, G z = F t z) {b : ℝ}
    (hfix : ∀ t z, b ≤ ‖z‖ → F t z = z) (c : BoundaryCoordinates S 1)
    (hc : (c.coord 0).target = ball 0 4) (hb : b < 4) :
    ∃ φ : E → S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : E × S => φ p.1 p.2) ∧
      (∀ t x, x ∉ (c.coord 0).source ∨ b ≤ ‖c.coord 0 x‖ → φ t x = x) ∧
      (∀ t, ∀ x ∈ (c.coord 0).source,
        φ t x ∈ (c.coord 0).source ∧ c.coord 0 (φ t x) = F t (c.coord 0 x)) ∧
      ∀ t, IsOrientationPreservingOn (φ t) univ := by
  set e := c.coord 0
  choose G hG hGF using hG
  have he := contMDiffOn_real (contMDiffOn_of_mem_maximalAtlas (c.coord_mem 0))
  have he' := contMDiffOn_real (contMDiffOn_symm_of_mem_maximalAtlas (c.coord_mem 0))
  have hK : closedBall (0 : ℂ) b ⊆ e.target := hc ▸ closedBall_subset_ball hb
  choose φ hφo hφe hφid using fun t => exists_supportedDiffeo he he'
    (hc ▸ (convex_ball (0 : ℂ) 4).isPreconnected) (hG t) (isCompact_closedBall 0 b) hK
    fun z hz => (hGF t z).trans (hfix t z (by simpa using (not_le.1 (by simpa using hz)).le))
  have hφe' : ∀ t, ∀ x ∈ e.source, φ t x = e.symm (F t (e x)) := fun t x hx => by
    rw [← hGF, ← hφe t _ (e.map_source hx), e.left_inv hx]
  have hFt : ∀ t, ∀ z ∈ e.target, F t z ∈ e.target := fun t z hz => by
    by_contra h
    have hb' : b ≤ ‖F t z‖ := (not_lt.1 fun h' => h (hK (by simpa using h'.le)))
    refine h ?_
    have h1 := hfix t _ hb'
    rw [← hGF, ← hGF] at h1
    rwa [← hGF, (G t).injective h1]
  have hout : ∀ t, ∀ x ∉ e.source, φ t x = x := fun t x hx =>
    hφid t x fun ⟨z, hz, h⟩ => hx (h ▸ e.map_target (hK hz))
  refine ⟨φ, fun ⟨t, x⟩ => ?_, fun t x hx => ?_, fun t x hx => ?_, hφo⟩
  · by_cases hx : x ∈ e.source
    · have h1 : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E × ℂ) ∞
          (fun p : E × S => (p.1, e p.2)) (t, x) := contMDiffAt_fst.prodMk_space
        ((he.contMDiffAt (e.open_source.mem_nhds hx)).comp (t, x) contMDiffAt_snd)
      refine ((he'.contMDiffAt (e.open_target.mem_nhds (hFt t _ (e.map_source hx)))).comp (t, x)
        (hF.contMDiff.contMDiffAt.comp (t, x) h1)).congr_of_eventuallyEq ?_
      filter_upwards [(e.open_source.preimage continuous_snd).mem_nhds hx] with p hp
        using hφe' p.1 p.2 hp
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [((((isCompact_closedBall (0 : ℂ) b).image_of_continuousOn
        (e.continuousOn_symm.mono hK)).isClosed.isOpen_compl).preimage continuous_snd).mem_nhds
        (x := (t, x)) fun ⟨z, hz, (h : e.symm z = x)⟩ => hx (h ▸ e.map_target (hK hz))] with p hp
        using hφid p.1 p.2 hp
  · by_cases hxs : x ∈ e.source
    · rw [hφe' t x hxs, hfix t _ (hx.resolve_left (not_not.2 hxs)), e.left_inv hxs]
    · exact hout t x hxs
  · have h := hFt t _ (e.map_source hx)
    rw [hφe' t x hx]
    exact ⟨e.map_target h, e.right_inv h⟩

/-- **The stretch of a disc** of a Riemann surface. -/
theorem exists_stretchFlow (c : BoundaryCoordinates S 1) (hc : (c.coord 0).target = ball 0 4)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 4) :
    ∃ (φ : ℝ → S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (r : ℝ → ℝ → ℝ),
      (∀ s t x, φ (s + t) x = φ s (φ t x)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × S => φ p.1 p.2) ∧
      (∀ t x, x ∉ (c.coord 0).source ∨ b ≤ ‖c.coord 0 x‖ → φ t x = x) ∧
      (∀ t ρ, 0 < r t ρ) ∧
      (∀ t, ∀ x ∈ (c.coord 0).source,
        φ t x ∈ (c.coord 0).source ∧ c.coord 0 (φ t x) = r t ‖c.coord 0 x‖ * c.coord 0 x) ∧
      (∀ t ≥ 0, ∀ x ∈ (c.coord 0).source, ‖c.coord 0 x‖ < a →
        c.coord 0 (φ t x) = Real.exp (-t) * c.coord 0 x) ∧
      ∀ t, IsOrientationPreservingOn (φ t) univ := by
  obtain ⟨F, r, hF, h0, hadd, hfix, hr, hFr, hexp⟩ := exists_planeStretch ha hab
  obtain ⟨φ, hφ, hid, hval, hφo⟩ := exists_discFamily hF (isOrientedDiffeo_flow hF h0 hadd) hfix c
    hc hb
  refine ⟨φ, r, fun s t x => ?_, hφ, hid, hr,
    fun t x hx => ⟨(hval t x hx).1, (hval t x hx).2.trans (hFr t _)⟩,
    fun t ht x hx hxa => (hval t x hx).2.trans (hexp t _ ht hxa), hφo⟩
  by_cases hx : x ∈ (c.coord 0).source
  · have h1 := hval t x hx
    have h2 := hval s _ h1.1
    refine (c.coord 0).injOn (hval _ x hx).1 h2.1 ?_
    rw [h2.2, h1.2, (hval _ x hx).2, hadd]
  · rw [hid _ x (.inl hx), hid t x (.inl hx), hid s x (.inl hx)]

end FurtherProofs.FloerNaturality
