/-
Slides of framed links inside an embedded region of the plane.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.Manifold.DiscNonseparating
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Basic

/-!
# Slides in an embedded plane region

A slide of a component of a framed link over another one takes place in an embedded disc with two
holes.  Here the disc and its holes may have any shape: two disjoint smooth discs inside a third one
are carried to the standard position by a diffeomorphism of the plane.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_diffeomorph_eq_discs`: the diffeomorphism.
* `FurtherNotions.RelativeHandlebody.isLinkSlide_of_discs`: the slide.
-/

open Set Function Metric Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

open FloerAnalysis FloerAnalysis.BP

/-- The composite of two discs is a disc. -/
theorem isDisc_comp {β θ : ℂ → ℂ} {O P : Set ℂ} (h : IsDisc β O) (hθ : IsDisc θ P) :
    IsDisc (β ∘ θ) (P ∩ θ ⁻¹' O) := by
  refine ⟨hθ.contMDiffOn.continuousOn.isOpen_inter_preimage hθ.isOpen h.isOpen,
    h.contMDiffOn.comp (hθ.contMDiffOn.mono inter_subset_left) fun _ hz => hz.2,
    fun a ha b hb hab => hθ.injOn ha.1 hb.1 (h.injOn ha.2 hb.2 hab), fun z hz => ?_⟩
  exact det_mfderiv_comp_pos (hθ.mdifferentiableAt hz.1) (h.mdifferentiableAt hz.2)
    (hθ.det_pos z hz.1) (h.det_pos _ hz.2)

/-- A positive homothety is a disc. -/
theorem isDisc_homothety (c : ℂ) {r : ℝ} (hr : 0 < r) : IsDisc (fun z => c + r • z) univ := by
  have hθ : ContDiff ℝ ∞ fun z : ℂ => c + r • z := contDiff_const.add (contDiff_id.const_smul r)
  refine ⟨isOpen_univ, hθ.contMDiff.contMDiffOn,
    fun a _ b _ hab => smul_right_injective ℂ hr.ne' (add_left_cancel hab), fun z _ => ?_⟩
  have hd : fderiv ℝ (fun z : ℂ => c + r • z) z = r • ContinuousLinearMap.id ℝ ℂ :=
    (((hasFDerivAt_id z).const_smul r).const_add c).fderiv
  refine lt_of_lt_of_eq ?_ (congrArg ContinuousLinearMap.det (mfderiv_eq_fderiv.trans hd :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => c + r • z) z = _)).symm
  show 0 < (r • ContinuousLinearMap.id ℝ ℂ).det
  rw [det_eq_im_conj_mul]
  simp [hr]

/-- An orientation preserving diffeomorphism of the plane is a disc. -/
theorem isDisc_diffeomorph (e : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)
    (he : ∀ q, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e q : ℂ →L[ℝ] ℂ).det) : IsDisc e univ :=
  ⟨isOpen_univ, e.contMDiff.contMDiffOn, e.injective.injOn, fun z _ => he z⟩

/-- A bijection that fixes the points outside a set `U` preserves every set that contains `U`. -/
theorem image_eq_of_fixes {X : Type*} (e : X ≃ X) {U V : Set X} (h : ∀ x ∉ U, e x = x)
    (hUV : U ⊆ V) : e '' V = V := by
  have key : ∀ x ∉ V, e.symm x = x := fun x hx => by
    rw [Equiv.symm_apply_eq, h x fun hU => hx (hUV hU)]
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    by_contra hc
    have h1 := key _ hc
    rw [e.symm_apply_apply] at h1
    exact hc (h1 ▸ hx)
  · intro x hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    by_contra hc
    have h1 := h _ fun hU => hc (hUV hU)
    rw [e.apply_symm_apply] at h1
    exact hc (h1 ▸ hx)

variable {β β₁ β₂ : ℂ → ℂ} {O O₁ O₂ : Set ℂ}

/-- Two disjoint smooth discs inside a third one are carried to the standard position by a
diffeomorphism of the plane: `β` becomes the disc of radius `7`, and `β₁` and `β₂` become the discs
of radius `2` with centres `-3` and `3`. -/
theorem exists_diffeomorph_eq_discs (hβ : IsDisc β O) (h₁ : IsDisc β₁ O₁) (h₂ : IsDisc β₂ O₂)
    (hO : closedBall 0 7 ⊆ O) (hO₁ : closedBall 0 2 ⊆ O₁) (hO₂ : closedBall 0 2 ⊆ O₂)
    (hs₁ : β₁ '' closedBall 0 2 ⊆ β '' ball 0 6) (hs₂ : β₂ '' closedBall 0 2 ⊆ β '' ball 0 6)
    (hd : Disjoint (β₁ '' closedBall 0 2) (β₂ '' closedBall 0 2)) :
    ∃ D : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, EqOn D β (ring 0 6) ∧
      D '' closedBall 0 7 = β '' closedBall 0 7 ∧
      (∀ z ∈ closedBall (0 : ℂ) 2, D (-3 + z) = β₁ z) ∧
      ∀ z ∈ closedBall (0 : ℂ) 2, D (3 + z) = β₂ z := by
  have hball : ∀ (c : ℂ) {r : ℝ} (hr : 0 < r), (fun z => c + r • z) '' closedBall (0 : ℂ) 1 =
      closedBall c r := fun c r hr => by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_closedBall_zero_iff] at hz
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith
    · intro z hz
      rw [mem_closedBall_iff_norm] at hz
      refine ⟨r⁻¹ • (z - c), ?_, by simp only [smul_inv_smul₀ hr.ne', add_sub_cancel]⟩
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
        inv_mul_le_iff₀ hr, mul_one]
      exact hz
  have hmem : ∀ (c : ℂ) {r : ℝ} (hr : 0 < r) {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 →
      c + r • z ∈ closedBall c r := fun c r hr z hz => hball c hr ▸ mem_image_of_mem _ hz
  have hex : ∀ {r : ℝ} (hr : 0 < r) {z : ℂ}, z ∈ closedBall (0 : ℂ) r →
      ∃ w ∈ closedBall (0 : ℂ) 1, r • w = z := fun {r} hr {z} hz => by
    obtain ⟨w, hw, h⟩ := (hball 0 hr).symm ▸ hz
    exact ⟨w, hw, by simpa using h⟩
  -- the big disc
  obtain ⟨e, he, -, heβ⟩ := exists_diffeomorph_carrying_disc isOpen_univ
    (isPreconnected_univ : IsPreconnected (univ : Set ℂ))
    (isDisc_homothety 0 (by norm_num : (0 : ℝ) < 7))
    (isDisc_comp hβ (isDisc_homothety 0 (by norm_num : (0 : ℝ) < 7))) (subset_univ _)
    (fun z hz => ⟨mem_univ _, hO (hmem 0 (by norm_num) hz)⟩) (subset_univ _) (subset_univ _)
  have heβ' : EqOn e β (closedBall 0 7) := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hex (by norm_num) hz
    simpa using heβ w hw
  have hU : ∀ {V : Set ℂ}, V ⊆ closedBall 0 7 → e '' V = β '' V := fun hV => (heβ'.mono hV).image_eq
  have h67 : ball (0 : ℂ) 6 ⊆ closedBall 0 7 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  set U : Set ℂ := β '' ball 0 6 with hUdef
  have hUo : IsOpen U := hβ.isOpen_image isOpen_ball (h67.trans hO)
  have hUc : IsPreconnected U := by
    rw [hUdef, ← hU h67]
    exact (convex_ball _ _).isPreconnected.image _ e.contMDiff.continuous.continuousOn
  -- the first hole
  have hd7 : ∀ {c : ℂ}, ‖c‖ = 3 → closedBall c 2 ⊆ ball 0 6 := fun {c} hc z hz => by
    rw [mem_closedBall_iff_norm] at hz
    rw [mem_ball_zero_iff]
    calc ‖z‖ = ‖(z - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
      _ < 6 := by linarith
  have hn3 : ‖(-3 : ℂ)‖ = 3 := by simp
  have hp3 : ‖(3 : ℂ)‖ = 3 := by simp
  have hdisc : ∀ c : ℂ, ‖c‖ = 3 → (fun z => e (c + (2 : ℝ) • z)) '' closedBall (0 : ℂ) 1 ⊆ U := by
    rintro c hc _ ⟨z, hz, rfl⟩
    rw [hUdef, ← hU h67]
    exact mem_image_of_mem _ (hd7 hc (hmem c (by norm_num) hz))
  have hβ2 : ∀ γ : ℂ → ℂ, (fun z => γ (0 + (2 : ℝ) • z)) '' closedBall (0 : ℂ) 1 =
      γ '' closedBall 0 2 := fun γ => by
    rw [← hball 0 (by norm_num : (0 : ℝ) < 2), image_image]
  have hk : ∀ {γ : ℂ → ℂ} {P : Set ℂ}, IsDisc γ P → closedBall 0 2 ⊆ P →
      ∃ P', IsDisc (fun z => γ (0 + (2 : ℝ) • z)) P' ∧ closedBall 0 1 ⊆ P' := fun h hP =>
    ⟨_, isDisc_comp h (isDisc_homothety 0 (by norm_num : (0 : ℝ) < 2)),
      fun z hz => ⟨mem_univ _, hP (hmem 0 (by norm_num) hz)⟩⟩
  obtain ⟨P₁, hP₁, hBP₁⟩ := hk h₁ hO₁
  obtain ⟨P₂, hP₂, hBP₂⟩ := hk h₂ hO₂
  obtain ⟨e₁, he₁, hfix₁, heβ₁⟩ := exists_diffeomorph_carrying_disc hUo hUc
    (isDisc_comp (isDisc_diffeomorph e he) (isDisc_homothety (-3) (by norm_num : (0 : ℝ) < 2)))
    hP₁ (fun _ _ => ⟨mem_univ _, mem_univ _⟩) hBP₁ (hdisc _ hn3) ((hβ2 β₁).trans_subset hs₁)
  -- the second hole
  set Q : Set ℂ := β₁ '' closedBall 0 2 with hQdef
  have hQ : (fun z => e₁ (e z)) '' closedBall (-3) 2 = Q := by
    rw [hQdef, ← hβ2 β₁, ← hball (-3) (by norm_num : (0 : ℝ) < 2), image_image]
    exact image_congr heβ₁
  have hQc : IsCompact Q := (isCompact_closedBall 0 2).image_of_continuousOn
    (h₁.contMDiffOn.continuousOn.mono hO₁)
  have hVc : IsPreconnected (U \ Q) := by
    rw [hQdef, ← hβ2 β₁]
    exact Manifold.isPreconnected_sdiff_image_closedBall hUo hUc
      (hP₁.contMDiffOn.continuousOn.mono hBP₁) (hP₁.injOn.mono hBP₁) ((hβ2 β₁).trans_subset hs₁)
  have hU₁ : ∀ {V : Set ℂ}, U ⊆ V → e₁ '' V = V := fun hV =>
    image_eq_of_fixes e₁.toEquiv hfix₁ hV
  have hdis : Disjoint (closedBall (-3 : ℂ) 2) (closedBall 3 2) := by
    refine closedBall_disjoint_closedBall ?_
    rw [dist_eq_norm, show (-3 : ℂ) - 3 = -6 by norm_num]
    norm_num
  obtain ⟨e₂, he₂, hfix₂, heβ₂⟩ := exists_diffeomorph_carrying_disc (hUo.sdiff hQc.isClosed) hVc
    (isDisc_comp (isDisc_diffeomorph (e.trans e₁) fun q => det_mfderiv_comp_pos (f := e) (g := e₁)
      (e.contMDiff.mdifferentiable (by simp) q) (e₁.contMDiff.mdifferentiable (by simp) _)
      (he q) (he₁ _)) (isDisc_homothety 3 (by norm_num : (0 : ℝ) < 2)))
    hP₂ (fun _ _ => ⟨mem_univ _, mem_univ _⟩) hBP₂ (by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨(hU₁ subset_rfl).subset
        (mem_image_of_mem e₁ (hdisc 3 hp3 (mem_image_of_mem _ hz))), ?_⟩
      rw [← hQ]
      rintro ⟨w, hw, h⟩
      have hwz : w = 3 + (2 : ℝ) • z := e.injective (e₁.injective h)
      exact disjoint_left.1 hdis hw (hwz ▸ hmem 3 (by norm_num) hz))
    (by rw [hβ2]; exact fun x hx => ⟨hs₂ hx, fun h => disjoint_left.1 hd h hx⟩)
  have hU₂ : ∀ {V : Set ℂ}, U ⊆ V → e₂ '' V = V := fun hV =>
    image_eq_of_fixes e₂.toEquiv hfix₂ (sdiff_subset.trans hV)
  have hUβ : U ⊆ β '' closedBall 0 7 := image_mono h67
  refine ⟨(e.trans e₁).trans e₂, fun z hz => ?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hz7 : z ∈ closedBall (0 : ℂ) 7 := by
      have := hz.1
      norm_num at this ⊢
      exact this
    have hzU : β z ∉ U := by
      rintro ⟨w, hw, h⟩
      exact hz.2 (hβ.injOn (hO (h67 hw)) (hO hz7) h ▸ hw)
    show e₂ (e₁ (e z)) = β z
    rw [heβ' hz7, hfix₁ _ hzU, hfix₂ _ fun h => hzU h.1]
  · show (e₂ ∘ e₁ ∘ e) '' closedBall 0 7 = _
    rw [image_comp, image_comp, hU subset_rfl, hU₁ hUβ, hU₂ hUβ]
  · obtain ⟨w, hw, rfl⟩ := hex (by norm_num) hz
    show e₂ (e₁ (e (-3 + _))) = _
    have h1 : e₁ (e (-3 + (2 : ℝ) • w)) = β₁ ((2 : ℝ) • w) := (heβ₁ w hw).trans (by rw [zero_add])
    rw [h1, hfix₂ _ fun h => h.2 (mem_image_of_mem _ hz)]
  · obtain ⟨w, hw, rfl⟩ := hex (by norm_num) hz
    exact (heβ₂ w hw).trans (by rw [zero_add])

section Slide

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Slides in a plane region.**  A region `Ω` of the plane is embedded in the manifold by `Γ`; it
contains a disc `β` without two holes, the inner parts of the discs `β₁` and `β₂`.  The ring round
the first hole and the ring at the outer boundary, each together with the ring round the second hole
and other components off the region, form framed links related by a slide. -/
theorem isLinkSlide_of_discs (hβ : IsDisc β O) (h₁ : IsDisc β₁ O₁) (h₂ : IsDisc β₂ O₂)
    (hO : closedBall 0 7 ⊆ O) (hO₁ : closedBall 0 2 ⊆ O₁) (hO₂ : closedBall 0 2 ⊆ O₂)
    (hs₁ : β₁ '' closedBall 0 2 ⊆ β '' ball 0 6) (hs₂ : β₂ '' closedBall 0 2 ⊆ β '' ball 0 6)
    (hd : Disjoint (β₁ '' closedBall 0 2) (β₂ '' closedBall 0 2)) {Γ : ℂ → M} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hΓ : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ Γ Ω) (hΓi : InjOn Γ Ω)
    (hΓd : ∀ z ∈ Ω, Injective (mfderiv 𝓘(ℝ, ℂ) I Γ z))
    (hsub : β '' closedBall 0 7 \ (β₁ '' ball 0 1 ∪ β₂ '' ball 0 1) ⊆ Ω) {C L L' : FramedLink I M}
    (hC : Disjoint (C : Set M) (Γ '' (β '' closedBall 0 7 \ (β₁ '' ball 0 1 ∪ β₂ '' ball 0 1))))
    (hL : (L : Set M) = (C : Set M) ∪ Γ '' (β₁ '' ring 0 1 ∪ β₂ '' ring 0 1))
    (hL' : (L' : Set M) = (C : Set M) ∪ Γ '' (β '' ring 0 6 ∪ β₂ '' ring 0 1)) :
    IsLinkSlide L L' := by
  obtain ⟨D, hD, hD7, hD₁, hD₂⟩ := exists_diffeomorph_eq_discs hβ h₁ h₂ hO hO₁ hO₂ hs₁ hs₂ hd
  have hshift : ∀ {c : ℂ} {γ : ℂ → ℂ}, (∀ z ∈ closedBall (0 : ℂ) 2, D (c + z) = γ z) →
      D '' ball c 1 = γ '' ball 0 1 ∧ D '' ring c 1 = γ '' ring 0 1 := fun {c γ} h => by
    have h2 : ∀ V : Set ℂ, V ⊆ closedBall 0 2 → D '' ((fun z => c + z) '' V) = γ '' V :=
      fun V hV => by
        rw [image_image]
        exact image_congr fun z hz => h z (hV hz)
    have hb : (fun z => c + z) '' ball 0 1 = ball c 1 := by simp
    have hr : (fun z => c + z) '' ring 0 1 = ring c 1 := by
      rw [ring, ring, image_sdiff (add_right_injective c), hb]
      simp
    rw [← hb, ← hr]
    refine ⟨h2 _ (ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)),
      h2 _ fun z hz => ?_⟩
    have := hz.1
    norm_num at this ⊢
    exact this
  obtain ⟨hb₁, hr₁⟩ := hshift hD₁
  obtain ⟨hb₂, hr₂⟩ := hshift hD₂
  have hdwh : D '' discWithHoles = β '' closedBall 0 7 \ (β₁ '' ball 0 1 ∪ β₂ '' ball 0 1) := by
    rw [discWithHoles, image_sdiff (f := D) D.injective, Set.image_union, hb₁, hb₂, hD7]
  have hmem : ∀ z ∈ discWithHoles, D z ∈ Ω := fun z hz => hsub (hdwh ▸ mem_image_of_mem D hz)
  refine ⟨Γ ∘ D, D ⁻¹' Ω, C, hΩ.preimage D.contMDiff.continuous, hmem,
    hΓ.comp D.contMDiff.contMDiffOn fun _ hz => hz, fun z hz => ?_,
    hΓi.comp D.injective.injOn hmem, ?_, ?_, ?_⟩
  · rw [mfderiv_comp z ((hΓ.contMDiffAt (hΩ.mem_nhds (hmem z hz))).mdifferentiableAt (by simp))
      (D.contMDiff.mdifferentiableAt (by simp))]
    exact (hΓd _ (hmem z hz)).comp (D.mfderivToContinuousLinearEquiv (by simp) z).injective
  · rwa [image_comp, hdwh]
  · rw [hL, image_comp, Set.image_union D, hr₁, hr₂]
  · rw [hL', image_comp, Set.image_union D, hD.image_eq, hr₂]

end Slide

end FurtherNotions.RelativeHandlebody

end
