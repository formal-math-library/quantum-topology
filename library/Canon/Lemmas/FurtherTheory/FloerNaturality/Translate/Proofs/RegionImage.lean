/-
Lemmas only: the small triangular regions of translates under diffeomorphisms.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FurtherTheory.FloerNaturality.Translate.Proofs.CarriedDirections
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegion

/-!
# The regions of translates under diffeomorphisms

An orientation preserving diffeomorphism of Riemann surfaces, which need not be holomorphic, carries
the triangular region of a small translate to one: a new conformal map exists by the Riemann
mapping theorem, and the directions of the sides are moved continuously, with their order.

## Main result

* `FurtherTheory.FloerNaturality.exists_isTranslateRegion_image`: the image region.
-/

open Set Metric Filter Topology Function Complex HeegaardFloer HeegaardFloer.ClassMaslov
  FloerAnalysis FloerAnalysis.Beltrami FloerAnalysis.HS FloerAnalysis.NICE
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheory.FloerNaturality

/-- Points of an arc of at most a half turn have continuous arguments. -/
theorem exists_continuousOn_arg {J : Set ℝ} {W : ℝ → ℂ} (hW : ContinuousOn W J) {lo hi m : ℝ}
    (hlo : m - π / 2 ≤ lo) (hhi : hi ≤ m + π / 2) (h : ∀ t ∈ J, W t ∈ arc lo hi) :
    ∃ τ : ℝ → ℝ, ContinuousOn τ J ∧ ∀ t ∈ J, τ t ∈ Icc lo hi ∧ exp (τ t * I) = W t ∧
      ∀ s ∈ Icc lo hi, exp (s * I) = W t → τ t = s := by
  have key' : ∀ t, ∀ s : ℝ, exp (s * I) = W t →
      W t * exp (-(m * I)) = exp ((s - m : ℝ) * I) := fun t s e => by
    rw [← e, ← exp_add]
    congr 1
    push_cast
    ring
  have key : ∀ t ∈ J, ∃ s ∈ Icc lo hi, circlePoint s = W t ∧
      W t * exp (-(m * I)) = exp ((s - m : ℝ) * I) := fun t ht => by
    obtain ⟨s, hs, e⟩ := h t ht
    exact ⟨s, hs, e, key' t s e⟩
  have hπ := Real.pi_pos
  have harg : ∀ t ∈ J, ∀ s ∈ Icc lo hi, W t * exp (-(m * I)) = exp ((s - m : ℝ) * I) →
      (W t * exp (-(m * I))).arg = s - m := fun t _ s hs e => by
    rw [e, arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> linarith [hs.1, hs.2]
  refine ⟨fun t => (W t * exp (-(m * I))).arg + m, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨s, hs, -, e⟩ := key t ht
    refine ContinuousWithinAt.add ?_ continuousWithinAt_const
    refine ContinuousAt.comp_continuousWithinAt (f := fun t => W t * exp (-(m * I)))
      (continuousAt_arg ?_) ((hW t ht).mul continuousWithinAt_const)
    rw [mem_slitPlane_iff, e, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    have h1 : -(π / 2) ≤ s - m := le_sub_iff_add_le'.2 (hlo.trans hs.1)
    have h2 : s - m ≤ π / 2 := sub_le_iff_le_add'.2 (hs.2.trans hhi)
    by_cases h3 : |s - m| = π / 2
    · right
      rcases abs_eq (by positivity) |>.1 h3 with h4 | h4 <;> rw [h4] <;> simp
    · left
      refine Real.cos_pos_of_mem_Ioo (abs_lt.1 ((abs_le.2 ⟨h1, h2⟩).lt_of_ne h3))
  · obtain ⟨s, hs, e, e'⟩ := key t ht
    have hst := harg t ht s hs e'
    beta_reduce
    rw [hst, sub_add_cancel]
    refine ⟨hs, e, fun s' hs' e₁ => ?_⟩
    have := harg t ht s' hs' (key' t s' e₁)
    linarith

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']

omit [RiemannSurface S] [RiemannSurface S'] in
/-- A diffeomorphism read in charts: a smooth map with derivatives of positive determinant, through
which the directions of curves are carried. -/
theorem exists_chartDerivative (h : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
    (hh : IsOrientationPreservingOn h univ) {φ : OpenPartialHomeomorph S ℂ}
    {φ' : OpenPartialHomeomorph S' ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S') {K : Set S} (hK : K ⊆ φ.source)
    (hK' : h '' K ⊆ φ'.source) :
    ∃ L : S → ℂ →L[ℝ] ℂ, ContinuousOn L K ∧ (∀ p ∈ K, 0 < (L p).det) ∧
      ∀ (c : Circle → S) (s : Circle), Continuous c → c s ∈ K → chartVelocity φ c s ≠ 0 →
        chartVelocity φ' (h ∘ c) s = L (c s) (chartVelocity φ c s) := by
  have hd : φ.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
  have hd' : φ'.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hφ').mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hφ').mdifferentiableOn (by simp)⟩
  have hr := mem_maximalAtlas_real hφ
  have hr' := mem_maximalAtlas_real hφ'
  set f : ℂ → ℂ := fun w => φ' (h (φ.symm w)) with hf
  set U : Set ℂ := φ.target ∩ φ.symm ⁻¹' (h ⁻¹' φ'.source) with hU
  have hUo : IsOpen U := φ.isOpen_inter_preimage_symm (φ'.open_source.preimage h.continuous)
  have hfU : ContDiffOn ℝ 1 f U := fun w hw => by
    refine ContDiffAt.contDiffWithinAt (contMDiffAt_iff_contDiffAt.1 ?_)
    exact ((contMDiffAt_of_mem_maximalAtlas hr' hw.2).of_le (by simp)).comp w
      ((h.contMDiff.contMDiffAt.of_le (by simp)).comp w
        (((contMDiffOn_symm_of_mem_maximalAtlas hr).contMDiffAt
          (φ.open_target.mem_nhds hw.1)).of_le (by simp)))
  have hKU : ∀ p ∈ K, φ p ∈ U := fun p hp => ⟨φ.map_source (hK hp), by
    rw [mem_preimage, φ.left_inv (hK hp)]
    exact hK' (mem_image_of_mem h hp)⟩
  refine ⟨fun p => fderiv ℝ f (φ p), ?_, fun p hp => ?_, fun c s hc hs hne => ?_⟩
  · exact (hfU.continuousOn_fderiv_of_isOpen hUo le_rfl).comp (φ.continuousOn.mono hK) hKU
  · have hps := hK hp
    have e : φ.symm (φ p) = p := φ.left_inv hps
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ p) :=
      hd.symm.mdifferentiableAt (φ.map_source hps)
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ' (h (φ.symm (φ p))) :=
      hd'.mdifferentiableAt (hKU p hp).2
    have key := BP.det_mfderiv_comp_pos (f := h ∘ φ.symm) (g := φ') (x := φ p)
      ((h.contMDiff.mdifferentiable (by simp) _).comp _
        ((contMDiffOn_symm_of_mem_maximalAtlas hr).contMDiffAt
          (φ.open_target.mem_nhds (φ.map_source hps)) |>.mdifferentiableAt (by simp)))
      ((contMDiffAt_of_mem_maximalAtlas hr' (hKU p hp).2).mdifferentiableAt (by simp))
      (BP.det_mfderiv_comp_pos ((contMDiffOn_symm_of_mem_maximalAtlas hr).contMDiffAt
          (φ.open_target.mem_nhds (φ.map_source hps)) |>.mdifferentiableAt (by simp))
        (h.contMDiff.mdifferentiable (by simp) _)
        (BP.det_mfderiv_pos_of_complex h1 (hd.symm.mfderiv_injective (φ.map_source hps)))
        (hh _ (mem_univ _)))
      (BP.det_mfderiv_pos_of_complex h2 (hd'.mfderiv_injective (hKU p hp).2))
    rwa [mfderiv_eq_fderiv] at key
  · set g : ℝ → ℂ := fun θ => φ (c (s * Circle.exp θ)) with hg
    have hg0 : g 0 = φ (c s) := by simp [hg]
    have hgd : HasDerivAt g (chartVelocity φ c s) 0 :=
      (differentiableAt_of_deriv_ne_zero hne).hasDerivAt
    have hfd : HasFDerivAt f (fderiv ℝ f (g 0)) (g 0) := by
      rw [hg0]
      exact ((hfU.contDiffAt (hUo.mem_nhds (hKU _ hs))).differentiableAt one_ne_zero).hasFDerivAt
    have hev : ∀ᶠ θ in 𝓝 (0 : ℝ), c (s * Circle.exp θ) ∈ φ.source := by
      have hcc : ContinuousAt (fun θ : ℝ => c (s * Circle.exp θ)) 0 := by fun_prop
      exact hcc.eventually_mem (φ.open_source.mem_nhds (by simpa using hK hs))
    have h1 := hfd.comp_hasDerivAt (0 : ℝ) hgd
    beta_reduce
    rw [← hg0]
    refine (h1.congr_of_eventuallyEq ?_).deriv
    filter_upwards [hev] with θ hθ
    simp only [hf, hg, comp_apply, φ.left_inv hθ]

variable [PreconnectedSpace S']

/-- **The image of the region of a translate** under a diffeomorphism is one. -/
theorem exists_isTranslateRegion_image {A K E : Set S} {α β γ : Circle → S} {Φ : S → ℂ} {Ψ : ℂ → S}
    {φ : OpenPartialHomeomorph S ℂ} (H : IsTranslateRegion A α β γ K E Φ Ψ φ)
    (hα : Continuous α) (hβ : Continuous β) (hγ : Continuous γ)
    (h : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') (hh : IsOrientationPreservingOn h univ)
    {φ' : OpenPartialHomeomorph S' ℂ} (hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S')
    (hK' : h '' K ⊆ φ'.source) :
    ∃ (Φ' : S' → ℂ) (Ψ' : ℂ → S'), IsTranslateRegion (h '' A) (h ∘ α) (h ∘ β) (h ∘ γ) (h '' K)
      (h '' E) Φ' Ψ' φ' ∧ Ψ' (-I) = h (Ψ (-I)) ∧ Ψ' I = h (Ψ I) ∧ Ψ' (-1) = h (Ψ (-1)) := by
  obtain ⟨L, hLc, hLpos, hL⟩ :=
    exists_chartDerivative h hh H.mem_maximalAtlas hφ' H.subset_source hK'
  have hR := H.region
  have hinj : Injective ⇑h := h.injective
  -- the conformal map
  set e : ℂ → S' := fun z => h (Ψ z) with he
  have hec : ContinuousOn e (closedBall 0 1) := h.continuous.comp_continuousOn hR.inv_continuousOn
  have hΨi : InjOn Ψ (closedBall 0 1) := fun z hz w hw hzw => by
    rw [← hR.right_inv z hz, ← hR.right_inv w hw, hzw]
  have hei : InjOn e (closedBall 0 1) := hinj.comp_injOn hΨi
  obtain ⟨ho, hne⟩ := isOpen_image_ball_and_ne_univ hec hei
  have himg : e '' closedBall 0 1 = h '' K := by
    rw [← hR.image_eq, image_image]
  obtain ⟨Lg, hLg, hLgpos⟩ : ∃ Lg : ℂ →L[ℝ] ℂ, HasFDerivAt (chartAt ℂ (e 0) ∘ e) Lg 0 ∧
      0 < signedArea (Lg 1) (Lg I) := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hΨd := hR.inv_mdifferentiable 0 h0
    have hint : Ψ 0 ∈ interior K := mem_interior.2 ⟨Ψ '' ball 0 1,
      (image_mono ball_subset_closedBall).trans hR.image_eq.subset,
      (isOpen_image_ball_and_ne_univ hR.inv_continuousOn hΨi).1, mem_image_of_mem Ψ h0⟩
    have hinjd : Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ) Ψ 0) := by
      have h1 := mfderiv_comp (0 : ℂ) (hR.mdifferentiable _ hint) hΨd
      have h2 : Φ ∘ Ψ =ᶠ[𝓝 0] id := by
        filter_upwards [isOpen_ball.mem_nhds h0] with z hz
          using hR.right_inv z (ball_subset_closedBall hz)
      rw [h2.mfderiv_eq, mfderiv_id] at h1
      exact Injective.of_comp (f := mfderiv 𝓘(ℂ) 𝓘(ℂ) Φ (Ψ 0)) fun v w hvw =>
        (ContinuousLinearMap.ext_iff.1 h1 v).trans
          (Eq.trans hvw (ContinuousLinearMap.ext_iff.1 h1 w).symm)
    have hΨr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ 0 :=
      HasMFDerivAt.mdifferentiableAt (f' := (mfderiv 𝓘(ℂ) 𝓘(ℂ) Ψ 0 : ℂ →L[ℂ] ℂ).restrictScalars ℝ)
        ⟨hΨd.continuousAt, (show HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) 0 Ψ)
          (mfderiv 𝓘(ℂ) 𝓘(ℂ) Ψ 0 : ℂ →L[ℂ] ℂ) (range 𝓘(ℂ)) (extChartAt 𝓘(ℂ) (0 : ℂ) 0) from
            hΨd.hasMFDerivAt.2).restrictScalars ℝ⟩
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e 0 :=
      (h.contMDiff.mdifferentiable (by simp) _).comp 0 hΨr
    have hdet := BP.det_mfderiv_comp_pos hΨr (h.contMDiff.mdifferentiable (by simp) (Ψ 0))
      (BP.det_mfderiv_pos_of_complex hΨd hinjd) (hh _ (mem_univ _))
    refine ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e 0, ?_, (det_eq_signedArea _).symm.trans_gt hdet⟩
    have h3 := hd.hasMFDerivAt.2
    simp only [writtenInExtChartAt, mfld_simps] at h3
    exact hasFDerivWithinAt_univ.1 h3
  have hπ := Real.pi_pos
  have hmemarc : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (Ψ z) = z := hR.right_inv
  have hAarc : e '' closedBall 0 1 ∩ h '' E ⊆ e '' arc (-(π / 2)) (π / 2) := by
    rintro _ ⟨⟨z, hz, rfl⟩, p, hp, hpe⟩
    obtain rfl := hinj hpe
    obtain ⟨h1, h2⟩ := hR.side_right _ (H.side_subset hp).2 hp
    rw [hmemarc z hz] at h1 h2
    exact mem_image_of_mem e (mem_arc_of_re_nonneg h1 h2)
  have hBarc : e '' closedBall 0 1 ∩ (range (h ∘ β) ∪ range (h ∘ γ)) ⊆
      e '' arc (π / 2) (3 * π / 2) := by
    rintro _ ⟨⟨z, hz, rfl⟩, hp⟩
    have hp' : Ψ z ∈ range β ∪ range γ := by
      rcases hp with ⟨s, hs⟩ | ⟨s, hs⟩
      exacts [Or.inl ⟨s, hinj hs⟩, Or.inr ⟨s, hinj hs⟩]
    obtain ⟨h1, h2⟩ := hR.side_left _ (hR.inv_mapsTo hz) hp'
    rw [hmemarc z hz] at h1 h2
    exact mem_image_of_mem e (mem_arc_of_re_nonpos h1 h2)
  obtain ⟨Φ', Ψ', hR', v0, v1, v2, s0, s1, s2⟩ := exists_isTriangleRegion_of_positive hec hei ho hne
    (a := 0) (by simp) hLg hLgpos (θ₁ := π / 2) (θ₂ := π) (by linarith) (by linarith) (by linarith)
    hAarc hBarc
  rw [himg] at hR'
  have hI : circlePoint (π / 2) = I := by simp [circlePoint, exp_pi_div_two_mul_I]
  have h1 : circlePoint π = -1 := by simp [circlePoint, exp_pi_mul_I]
  rw [hI] at v1
  rw [h1] at v2
  refine ⟨Φ', Ψ', ⟨hR', H.isCompact_side.image h.continuous, ?_, ?_, ?_, hφ', hK', ?_⟩, v0, v1, v2⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨⟨s, hs⟩, hpK⟩ := H.side_subset hp
    exact ⟨⟨s, congrArg h hs⟩, mem_image_of_mem h hpK⟩
  · rw [v0]
    exact mem_image_of_mem h H.vertex_mem
  · rw [← image_inter hinj, ← image_sdiff hinj]
    exact h.toHomeomorph.isClosedMap _ H.isClosed_rest
  -- the points of the old disc
  set W : ℝ → ℂ := fun t => Φ (h.symm (Ψ' (exp (t * I)))) with hW
  have hcb : ∀ t : ℝ, exp (t * I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le
  have hsymm : ∀ t : ℝ, h.symm (Ψ' (exp (t * I))) ∈ K := fun t => by
    obtain ⟨p, hp, hpe⟩ := hR'.inv_mapsTo (hcb t)
    rw [← hpe, h.symm_apply_apply]
    exact hp
  have hWc : Continuous W := hR.continuousOn.comp_continuous
    (h.symm.continuous.comp (hR'.inv_continuousOn.comp_continuous (by fun_prop) hcb)) hsymm
  have hWe : ∀ t, e (W t) = Ψ' (exp (t * I)) := fun t => by
    simp only [he, hW, hR.left_inv _ (hsymm t), h.apply_symm_apply]
  have hWb : ∀ t, W t ∈ closedBall (0 : ℂ) 1 := fun t => hR.mapsTo (hsymm t)
  have hWarc : ∀ {lo hi t : ℝ}, Ψ' (exp (t * I)) ∈ e '' arc lo hi → W t ∈ arc lo hi :=
    fun {lo hi t} ⟨z, hz, hze⟩ => by
      have hz' : z ∈ closedBall (0 : ℂ) 1 := by
        obtain ⟨s, -, rfl⟩ := hz
        exact hcb s
      rwa [← hei hz' (hWb t) (hze.trans (hWe t).symm)]
  -- the linear parts
  set D : ℂ → ℂ →L[ℝ] ℂ := fun z => L (Ψ z) with hD
  have hDc : ContinuousOn D (closedBall 0 1) := hLc.comp hR.inv_continuousOn hR.inv_mapsTo
  have hDlt : ∀ z ∈ closedBall (0 : ℂ) 1, ‖dbarMap (D z)‖ < ‖dzMap (D z)‖ := fun z hz =>
    norm_dbarMap_lt (hLpos _ (hR.inv_mapsTo hz))
  have hDne : ∀ z ∈ closedBall (0 : ℂ) 1, dzMap (D z) ≠ 0 := fun z hz =>
    norm_pos_iff.1 ((norm_nonneg _).trans_lt (hDlt z hz))
  have hdz : Continuous dzMap := by unfold dzMap; fun_prop
  have hdb : Continuous dbarMap := by unfold dbarMap; fun_prop
  obtain ⟨u, huc, hue⟩ := ContinuousLog.hasLogOn_of_isCompact_convex
    (isCompact_closedBall (0 : ℂ) 1) (convex_closedBall 0 1) (hdz.comp_continuousOn hDc) hDne
  set μ : ℂ → ℂ := fun z => dbarMap (D z) / dzMap (D z) with hμd
  have hμc : ContinuousOn μ (closedBall 0 1) :=
    (hdb.comp_continuousOn hDc).div (hdz.comp_continuousOn hDc) hDne
  have hμ : ∀ z ∈ closedBall (0 : ℂ) 1, ‖μ z‖ < 1 := fun z hz => by
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hDne z hz))]
    exact hDlt z hz
  -- one side
  have side : ∀ {c : Circle → S} {σ : ℝ → Circle} {l : ℝ → ℝ} {lo hi m : ℝ}, Continuous c →
      m - π / 2 ≤ lo → hi ≤ m + π / 2 → (∀ t ∈ Icc lo hi, c (σ t) = Ψ (exp (t * I))) →
      ContinuousOn l (Icc lo hi) →
      (∀ t ∈ Icc lo hi, turn (chartVelocity φ c (σ t)) = exp ((2 * l t : ℝ) * I)) →
      (∀ t ∈ Icc lo hi, W t ∈ arc lo hi) →
      ∃ (σ' : ℝ → Circle) (l' : ℝ → ℝ), (∀ t ∈ Icc lo hi, (h ∘ c) (σ' t) = Ψ' (exp (t * I))) ∧
        ContinuousOn l' (Icc lo hi) ∧
        (∀ t ∈ Icc lo hi, turn (chartVelocity φ' (h ∘ c) (σ' t)) = exp ((2 * l' t : ℝ) * I)) ∧
        ∀ t ∈ Icc lo hi, W t = exp (t * I) → l' t = carriedArg (u (W t)) (μ (W t)) (l t) := by
    intro c σ l lo hi m hc hlo hhi hσ hl hlσ harc
    obtain ⟨τ, hτc, hτ⟩ := exists_continuousOn_arg hWc.continuousOn hlo hhi harc
    have hcW : ∀ t ∈ Icc lo hi, c (σ (τ t)) = Ψ (W t) := fun t ht => by
      rw [hσ _ (hτ t ht).1, (hτ t ht).2.1]
    refine ⟨fun t => σ (τ t), fun t => carriedArg (u (W t)) (μ (W t)) (l (τ t)), fun t ht => ?_,
      continuousOn_carriedArg (huc.comp hWc.continuousOn fun t _ => hWb t)
        (hμc.comp hWc.continuousOn fun t _ => hWb t) (hl.comp hτc fun t ht => (hτ t ht).1)
        fun t _ => hμ _ (hWb t), fun t ht => ?_, fun t ht hWt => ?_⟩
    · rw [comp_apply, hcW t ht]
      exact hWe t
    · have hv := hlσ _ (hτ t ht).1
      have hv0 : chartVelocity φ c (σ (τ t)) ≠ 0 := fun h0 =>
        exp_ne_zero _ (hv.symm.trans (by simp [h0, turn]))
      beta_reduce
      rw [hL c _ hc (by rw [hcW t ht]; exact hR.inv_mapsTo (hWb t)) hv0, hcW t ht]
      refine turn_map_eq (hue _ (hWb t)) ?_ (hμ _ (hWb t)) hv
      rw [hμd, div_mul_cancel₀ _ (hDne _ (hWb t))]
    · beta_reduce
      rw [(hτ t ht).2.2 t ht hWt.symm]
  -- the three sides
  obtain ⟨σa, σb, σc, La, Lb, Lc, ha, hc, hb, hLa, hLc', hLb, hLa', hLc'', hLb', k0, k1, k2⟩ :=
    H.directions
  have hre : ∀ t : ℝ, (exp (t * I)).re = Real.cos t := exp_ofReal_mul_I_re
  have him : ∀ t : ℝ, (exp (t * I)).im = Real.sin t := exp_ofReal_mul_I_im
  have ht0 : ∀ t ∈ Icc (-(π / 2)) (π / 2), W t ∈ arc (-(π / 2)) (π / 2) := fun t ht =>
    hWarc (s0 _ (norm_exp_ofReal_mul_I t) (by rw [hre]; exact Real.cos_nonneg_of_mem_Icc ht))
  have ht1 : ∀ t ∈ Icc (π / 2) π, W t ∈ arc (π / 2) π := fun t ht =>
    hWarc (s1 _ (norm_exp_ofReal_mul_I t)
      (by rw [hre]; exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
      (by rw [him]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2))
  have ht2 : ∀ t ∈ Icc π (3 * π / 2), W t ∈ arc π (3 * π / 2) := fun t ht =>
    hWarc (s2 _ (norm_exp_ofReal_mul_I t)
      (by rw [hre]; exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1])
            (by linarith [ht.2]))
      (by rw [him, ← neg_nonneg, ← Real.sin_sub_pi]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])))
  obtain ⟨τa, la, pa, ca, da, ea⟩ := side (m := 0) hα (by linarith) (by linarith) ha hLa hLa' ht0
  obtain ⟨τc, lc, pc, cc, dc, ec⟩ := side (m := π) hγ (by linarith) (by linarith) hc hLc' hLc'' ht1
  obtain ⟨τb, lb, pb, cb, db, eb⟩ := side (m := π) hβ (by linarith) (by linarith) hb hLb hLb' ht2
  -- the corners
  have hcorner : ∀ t : ℝ, Ψ' (exp (t * I)) = h (Ψ (exp (t * I))) → W t = exp (t * I) := fun t ht =>
    hei (hWb t) (hcb t) ((hWe t).trans ht)
  have w1 : W (π / 2) = exp ((π / 2 : ℝ) * I) := hcorner _ (by
    rw [show exp ((π / 2 : ℝ) * I) = I from hI]; exact v1)
  have w2 : W π = exp (π * I) := hcorner _ (by rw [show exp (π * I) = -1 from h1]; exact v2)
  have q0 : exp ((-(π / 2) : ℝ) * I) = -I := by
    rw [ofReal_neg, neg_mul, exp_neg, show exp ((π / 2 : ℝ) * I) = I from hI, inv_I]
  have q3 : exp ((3 * π / 2 : ℝ) * I) = -I := by
    rw [← q0, show ((3 * π / 2 : ℝ) * I : ℂ) = (-(π / 2) : ℝ) * I + 2 * π * I by push_cast; ring]
    exact exp_periodic _
  have w0 : W (-(π / 2)) = exp ((-(π / 2) : ℝ) * I) := hcorner _ (by rw [q0]; exact v0)
  have w3 : W (3 * π / 2) = exp ((3 * π / 2 : ℝ) * I) := hcorner _ (by rw [q3]; exact v0)
  refine ⟨τa, τb, τc, la, lb, lc, pa, pc, pb, ca, cc, cb, da, dc, db, ?_, ?_, ?_⟩
  · rw [eb _ (right_mem_Icc.2 (by linarith)) w3, ea _ (left_mem_Icc.2 (by linarith)) w0, w0, w3, q0,
      q3, sub_add, ← carriedArg_sub_pi]
    exact carriedArg_sub_mem (hμ _ (by simp)) (by convert k0 using 1; ring)
  · rw [ec _ (right_mem_Icc.2 (by linarith)) w2, eb _ (left_mem_Icc.2 (by linarith)) w2]
    exact carriedArg_sub_mem (hμ _ (hWb π)) k1
  · rw [ec _ (left_mem_Icc.2 (by linarith)) w1, ea _ (right_mem_Icc.2 (by linarith)) w1, sub_add,
      ← carriedArg_sub_pi]
    exact carriedArg_sub_mem (hμ _ (hWb _)) (by convert k2 using 1; ring)

end FurtherTheory.FloerNaturality

end
