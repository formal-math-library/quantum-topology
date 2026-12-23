/-
Connected sums of a surface with a torus that carries two circles crossing once.
-/
import Canon.Lemmas.FloerAnalysis.CONT.DiagramPushforward
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.FloerAnalysis.Stab.Proofs.Uniqueness

/-!
# Connected sums with a torus

A connected sum of a closed surface with a torus that carries two circles crossing once is given by
a diffeomorphism of the surface without one point with the sum without the two circles.  Two sums
at one point differ by a diffeomorphism which carries the circles to the circles and moves nothing
off a given neighbourhood of the point, in every genus; for pointed diagrams this is
`FloerAnalysis.PointedDiagram.IsStabilisationMap.exists_diffeomorph`, whose proof is followed.

## Main definitions

* `FurtherTheory.FloerNaturality.Placement.IsTorusSum p α β f`: the map `f` forms the sum at `p`.

## Main results

* `FurtherTheory.FloerNaturality.Placement.IsTorusSum.exists_diffeomorph`: uniqueness.
* `FurtherTheory.FloerNaturality.Placement.IsTorusSum.trans_diffeomorph`,
  `FurtherTheory.FloerNaturality.Placement.IsTorusSum.diffeomorph_trans`: transport.
-/

open Set Filter Function Topology Complex HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S']

/-- The map `f` exhibits `S'` as the connected sum of `S`, at the point `p`, with a torus that
carries the circles `α` and `β`, which cross once. -/
structure IsTorusSum [RiemannSurface S] [RiemannSurface S'] (p : S) (α β : Circle → S')
    (f : OpenPartialHomeomorph S S') : Prop where
  /-- The first circle is smoothly embedded. -/
  lower_isSmoothEmbedding : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ α
  /-- The second circle is smoothly embedded. -/
  upper_isSmoothEmbedding : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ β
  /-- The circles have one common point. -/
  inter_eq : ∃ c, range α ∩ range β = {c}
  /-- They cross there. -/
  transverse : ∀ s t, α s = β t → ((starRingEnd ℂ) (velocity α s) * velocity β t).im ≠ 0
  /-- The map is defined off the point. -/
  source_eq : f.source = {p}ᶜ
  /-- Its image is the surface without the circles. -/
  target_eq : f.target = (range α ∪ range β)ᶜ
  /-- It is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source
  /-- Its inverse is smooth. -/
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target
  /-- It preserves orientation. -/
  isOrientationPreservingOn : IsOrientationPreservingOn f f.source

/-- A smoothly embedded circle is a family of one curve with smooth parametrisation. -/
theorem isCurveFamily_single [RiemannSurface S] {α : Circle → S}
    (h : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ α) :
    CurveFamily.IsCurveFamily (fun _ : Fin 1 => α) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => α (Circle.exp θ) := by
  have := SmoothEmbedding.isManifold_real S
  exact ⟨Diag.isCurveFamily_of_isSmoothEmbedding (fun _ => h)
    fun i j hij => absurd (Subsingleton.elim i j) hij, h.contMDiff.comp contMDiff_circleExp⟩

namespace IsTorusSum

variable {S₁ S₂ : Type*} [RiemannSurface S] [CompactSpace S] [TopologicalSpace S₁]
  [ChartedSpace ℂ S₁] [RiemannSurface S₁] [CompactSpace S₁] [TopologicalSpace S₂]
  [ChartedSpace ℂ S₂] [RiemannSurface S₂] [CompactSpace S₂] {p : S} {α₁ β₁ : Circle → S₁}
  {α₂ β₂ : Circle → S₂} {f₁ : OpenPartialHomeomorph S S₁} {f₂ : OpenPartialHomeomorph S S₂}

/-- **Two sums at one point differ by a diffeomorphism** which moves nothing off a neighbourhood
of the point. -/
theorem exists_diffeomorph (h₁ : IsTorusSum p α₁ β₁ f₁) (h₂ : IsTorusSum p α₂ β₂ f₂) {O : Set S}
    (hO : O ∈ 𝓝 p) :
    ∃ Φ : S₁ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₂, IsOrientationPreservingOn Φ univ ∧
      Φ '' range α₁ = range α₂ ∧ Φ '' range β₁ = range β₂ ∧ ∀ x ∉ O, Φ (f₁ x) = f₂ x := by
  classical
  obtain ⟨hα₁, hβ₁, ⟨c₁, hc₁⟩, ht₁, hsrc₁, htgt₁, hf₁, hf₁', hor₁⟩ := h₁
  obtain ⟨hα₂, hβ₂, ⟨c₂, hc₂⟩, ht₂, hsrc₂, htgt₂, hf₂, hf₂', hor₂⟩ := h₂
  -- the diffeomorphism near the circles
  obtain ⟨⟨sa, hsa⟩, tb, htb⟩ : c₁ ∈ range α₁ ∧ c₁ ∈ range β₁ := hc₁.ge rfl
  obtain ⟨⟨sa', hsa'⟩, tb', htb'⟩ : c₂ ∈ range α₂ ∧ c₂ ∈ range β₂ := hc₂.ge rfl
  obtain ⟨E, hEs, hE, hE', hEd, hEa, hEb⟩ := Stab.exists_crossGerm
    (isCurveFamily_single hα₁).1 (isCurveFamily_single hβ₁).1
    (isCurveFamily_single hα₁).2 (isCurveFamily_single hβ₁).2
    (hsa.trans htb.symm) (hsa ▸ hc₁) (ht₁ _ _ (hsa.trans htb.symm))
    (isCurveFamily_single hα₂).1 (isCurveFamily_single hβ₂).1
    (isCurveFamily_single hα₂).2 (isCurveFamily_single hβ₂).2
    (hsa'.trans htb'.symm) (hsa' ▸ hc₂) (ht₂ _ _ (hsa'.trans htb'.symm))
  set A₁ : Set S₁ := range α₁ ∪ range β₁ with hA₁
  set A₂ : Set S₂ := range α₂ ∪ range β₂ with hA₂
  have hEA : E '' A₁ = A₂ := by rw [hA₁, hA₂, image_union, hEa, hEb]
  -- read in the old surface it is a germ at the point
  set h : S → S := fun x => f₂.symm (E (f₁ x)) with hh
  have hgood : ∀ x, x ≠ p → f₁ x ∈ E.source → E (f₁ x) ∈ f₂.target ∧ h x ≠ p := by
    intro x hxp hxE
    have hmem : E (f₁ x) ∈ f₂.target := by
      rw [htgt₂, mem_compl_iff, ← hEA]
      rintro ⟨y, hy, he⟩
      obtain rfl := E.injOn (hEs hy) hxE he
      exact (htgt₁ ▸ f₁.map_source (hsrc₁ ▸ hxp) : f₁ x ∈ A₁ᶜ) hy
    exact ⟨hmem, fun e => (hsrc₂ ▸ f₂.map_target hmem : h x ∈ ({p}ᶜ : Set _)) e⟩
  have hnear : ∀ᶠ x in 𝓝[≠] p, f₁ x ∈ E.source :=
    Stab.eventually_mem_of_compl_target f₁ hsrc₁ E.open_source
      (by rw [htgt₁, compl_compl]; exact hEs)
  have hlim : Tendsto h (𝓝[≠] p) (𝓝 p) := by
    refine tendsto_nhds.2 fun V hV hpV => ?_
    obtain ⟨U₂, hU₂, hA₂U, hU₂V⟩ := Stab.exists_isOpen_compl_target f₂ hsrc₂ hV hpV
    have hev := Stab.eventually_mem_of_compl_target f₁ hsrc₁
      (E.isOpen_inter_preimage hU₂) (fun y hy => ?_)
    · filter_upwards [hev, self_mem_nhdsWithin] with x hx hxp
      exact hU₂V _ ⟨hx.2, (hgood x hxp hx.1).1⟩
    · rw [htgt₁, compl_compl] at hy
      refine ⟨hEs hy, hA₂U ?_⟩
      rw [htgt₂, compl_compl]
      exact hEA.le (mem_image_of_mem E hy)
  -- a plane about the point inside the neighbourhood
  obtain ⟨e, hes, he0, heO, he, he', hed, hed'⟩ := Stab.exists_planeParametrisation hO
  have hl : ∀ w, e.symm (e w) = w := fun w => e.left_inv (hes ▸ mem_univ w)
  have het : ∀ w, e w ∈ e.target := fun w => e.map_source (hes ▸ mem_univ w)
  have hep : ∀ w, w ≠ 0 → e w ≠ p := fun w hw h0 =>
    hw (by simpa [hl] using congrArg e.symm (h0.trans he0.symm))
  have hpt : p ∈ e.target := he0 ▸ het 0
  obtain ⟨M, hMp, hM, hMgood⟩ : ∃ M : Set S, p ∈ M ∧ IsOpen M ∧
      ∀ x ∈ M, x ≠ p → f₁ x ∈ E.source ∧ h x ∈ e.target := by
    obtain ⟨M, hM, hMo, hpM⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
      (hnear.and (hlim.eventually (e.open_target.mem_nhds hpt))))
    exact ⟨M, hpM, hMo, hM⟩
  set g : ℂ → ℂ := fun w => e.symm (h (e w)) with hg
  set W : Set ℂ := e ⁻¹' M with hW
  have hWo : IsOpen W := hM.preimage he.continuous
  have h0W : (0 : ℂ) ∈ W := show e 0 ∈ M from he0 ▸ hMp
  have hgd : ∀ w ∈ W, w ≠ 0 →
      ContDiffAt ℝ ∞ g w ∧ 0 < (fderiv ℝ g w).det ∧ g w ≠ 0 ∧ e (g w) = h (e w) := by
    intro w hw hw0
    obtain ⟨hxE, hxt⟩ := hMgood _ hw (hep w hw0)
    obtain ⟨hEt, hhp⟩ := hgood _ (hep w hw0) hxE
    have hxs : e w ∈ f₁.source := hsrc₁ ▸ hep w hw0
    have d1 := he.contMDiffAt (x := w)
    have d2 := hf₁.contMDiffAt (f₁.open_source.mem_nhds hxs)
    have d3 := hE.contMDiffAt (E.open_source.mem_nhds hxE)
    have d4 := hf₂'.contMDiffAt (f₂.open_target.mem_nhds hEt)
    have d5 := he'.contMDiffAt (e.open_target.mem_nhds hxt)
    have c3 := d2.comp w d1
    have c4 := d3.comp w c3
    have c5 := d4.comp w c4
    refine ⟨contMDiffAt_iff_contDiffAt.1 (d5.comp w c5), ?_, ?_, ?_⟩
    · have n : (∞ : WithTop ℕ∞) ≠ 0 := by simp
      have m1 := det_mfderiv_comp (g := e.symm) (f := f₂.symm ∘ (E ∘ (f₁ ∘ e))) (x := w)
        (d5.mdifferentiableAt n) (c5.mdifferentiableAt n)
      have m2 := det_mfderiv_comp (g := f₂.symm) (f := E ∘ (f₁ ∘ e)) (x := w)
        (d4.mdifferentiableAt n) (c4.mdifferentiableAt n)
      have m3 := det_mfderiv_comp (g := E) (f := f₁ ∘ e) (x := w)
        (d3.mdifferentiableAt n) (c3.mdifferentiableAt n)
      have m4 := det_mfderiv_comp (g := f₁) (f := e) (x := w)
        (d2.mdifferentiableAt n) (d1.mdifferentiableAt n)
      have key : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g w : ℂ →L[ℝ] ℂ).det := by
        refine lt_of_lt_of_eq ?_ m1.symm
        refine mul_pos (hed' _ hxt) (lt_of_lt_of_eq ?_ m2.symm)
        refine mul_pos (Stab.det_mfderiv_symm_pos f₂ hf₂ hf₂' hor₂ hEt)
          (lt_of_lt_of_eq ?_ m3.symm)
        exact mul_pos (hEd _ hxE) (lt_of_lt_of_eq (mul_pos (hor₁ _ hxs) (hed w)) m4.symm)
      rwa [mfderiv_eq_fderiv] at key
    · intro h0
      refine hhp ?_
      rw [← e.right_inv hxt, show e.symm (h (e w)) = 0 from h0, he0]
    · exact e.right_inv hxt
  have hginj : InjOn g (W \ {0}) := by
    intro u hu v hv huv
    obtain ⟨hu1, hu2⟩ := hMgood _ hu.1 (hep u hu.2)
    obtain ⟨hv1, hv2⟩ := hMgood _ hv.1 (hep v hv.2)
    have e1 : h (e u) = h (e v) := e.symm.injOn hu2 hv2 huv
    have e2 := f₂.symm.injOn (hgood _ (hep u hu.2) hu1).1 (hgood _ (hep v hv.2) hv1).1 e1
    have e3 := f₁.injOn (hsrc₁ ▸ hep u hu.2) (hsrc₁ ▸ hep v hv.2) (E.injOn hu1 hv1 e2)
    simpa [hl] using congrArg e.symm e3
  have hglim : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto e (𝓝[≠] 0) (𝓝[≠] p) := tendsto_nhdsWithin_iff.2
      ⟨(he.continuous.tendsto' 0 p he0).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun w hw => hep w hw⟩
    have h2 := (e.continuousAt_symm hpt).tendsto
    rw [show e.symm p = 0 by rw [← he0, hl]] at h2
    exact h2.comp (hlim.comp h1)
  obtain ⟨H, hH0, hHg, hHd, hHd', C, hC, hCid⟩ := exists_homeomorph_puncturedGerm
    (hWo.mem_nhds h0W) (fun w hw => (hgd w hw.1 hw.2).1.contDiffWithinAt) hginj
    (fun w hw hw0 => (hgd w (interior_subset hw) hw0).2.1)
    (fun w hw hw0 => (hgd w hw hw0).2.2.1) hglim
  obtain ⟨T, hTs, hTt, hT, hT', hTd, hTe, hTid⟩ :=
    Stab.exists_puncturedImplant e hes he he' hed hed' H hH0 hHd hHd' hC hCid
  rw [he0] at hTs hTt
  obtain ⟨N, hpN, hN, hNeq⟩ : ∃ N : Set S, p ∈ N ∧ IsOpen N ∧
      ∀ x ∈ N, x ≠ p → T x = h x ∧ f₁ x ∈ E.source := by
    obtain ⟨V, hV, hVo, h0V⟩ := eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (hHg.and (eventually_mem_nhdsWithin.and
        (mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds h0W)))))
    refine ⟨e '' V, he0 ▸ mem_image_of_mem e h0V,
      e.isOpen_image_of_subset_source hVo (hes ▸ subset_univ V), ?_⟩
    rintro _ ⟨w, hw, rfl⟩ hwp
    have hw0 : w ≠ 0 := fun e' => hwp (e' ▸ he0)
    obtain ⟨hHw, -, hwW⟩ := hV w hw hw0
    refine ⟨?_, (hMgood _ hwW hwp).1⟩
    rw [hTe, hHw, (hgd w hwW hw0).2.2.2]
  -- glue the two pieces
  obtain ⟨U, hU, hAU, hUN⟩ := Stab.exists_isOpen_compl_target f₁ hsrc₁ hN hpN
  set inner := E.restrOpen U hU with hinner
  set outer := f₁.symm ≫ₕ (T ≫ₕ f₂) with houter
  have hos : outer.source = f₁.target := by
    ext y
    refine ⟨fun hy => hy.1, fun hy => ⟨hy, ?_⟩⟩
    have h1 : f₁.symm y ∈ T.source := by rw [hTs, ← hsrc₁]; exact f₁.map_target hy
    refine ⟨h1, ?_⟩
    show T (f₁.symm y) ∈ f₂.source
    rw [hsrc₂, ← hTt]
    exact T.map_source h1
  have hot : outer.target = f₂.target := by
    ext y
    refine ⟨fun hy => hy.1.1, fun hy => ?_⟩
    have h1 : f₂.symm y ∈ T.target := by rw [hTt, ← hsrc₂]; exact f₂.map_target hy
    refine ⟨⟨hy, h1⟩, ?_⟩
    show T.symm (f₂.symm y) ∈ f₁.source
    rw [hsrc₁, ← hTs]
    exact T.map_target h1
  have hA₁U : A₁ ⊆ U := fun y hy => hAU (by rw [htgt₁, compl_compl]; exact hy)
  have hagree : EqOn outer inner (outer.source ∩ inner.source) := by
    rintro y ⟨hy, hyE, hyU⟩
    rw [hos] at hy
    have hxp : f₁.symm y ≠ p := by
      have := f₁.map_target hy
      rwa [hsrc₁] at this
    obtain ⟨e1, -⟩ := hNeq _ (hUN y ⟨hyU, hy⟩) hxp
    show f₂ (T (f₁.symm y)) = E y
    rw [e1]
    show f₂ (f₂.symm (E (f₁ (f₁.symm y)))) = E y
    have := (hgood _ hxp (by rw [f₁.right_inv hy]; exact hyE)).1
    rw [f₁.right_inv hy] at this ⊢
    exact f₂.right_inv this
  obtain ⟨F, hFs, hFt, hFo, hFi, hFo', hFi'⟩ := Stab.exists_glue outer inner hagree (by
    rintro x hx y hy hxy
    by_cases hyA : y ∈ A₁
    · have : E y ∈ A₂ := hEA ▸ mem_image_of_mem E hyA
      have hmem : outer x ∈ f₂.target := hot ▸ outer.map_source hx
      rw [hxy, htgt₂] at hmem
      exact absurd this hmem
    · have hyo : y ∈ outer.source := by rw [hos, htgt₁]; exact hyA
      exact outer.injOn hx hyo (hxy.trans (hagree ⟨hyo, hy⟩).symm))
  have hFsu : F.source = univ := by
    rw [hFs, hos, htgt₁]
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ A₁
    exacts [Or.inr ⟨hEs hy, hA₁U hy⟩, Or.inl hy]
  have hFtu : F.target = univ := by
    rw [hFt, hot, htgt₂]
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ A₂
    · rw [← hEA] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact Or.inr (inner.map_source ⟨hEs hx, hA₁U hx⟩)
    · exact Or.inl hy
  have ho : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ outer outer.source :=
    (hf₂.comp (hT.mono inter_subset_left) fun _ hx => hx.2).comp
      (hf₁'.mono inter_subset_left) fun _ hx => hx.2
  have ho' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ outer.symm outer.target :=
    hf₁.comp ((hT'.comp (hf₂'.mono inter_subset_left) fun _ hx => hx.2).mono inter_subset_left)
      fun _ hx => hx.2
  have hFsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F := contMDiffOn_univ.1 (hFsu ▸ hFs ▸
    (ho.congr hFo).union_of_isOpen ((hE.mono inter_subset_left).congr hFi)
      outer.open_source inner.open_source)
  have hFsm' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F.symm := contMDiffOn_univ.1 (hFtu ▸ hFt ▸
    (ho'.congr hFo').union_of_isOpen ((hE'.mono inter_subset_left).congr hFi')
      outer.open_target inner.open_target)
  let Φ : S₁ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₂ :=
    { toFun := F
      invFun := F.symm
      left_inv := fun x => F.left_inv (hFsu ▸ mem_univ x)
      right_inv := fun y => F.right_inv (hFtu ▸ mem_univ y)
      contMDiff_toFun := hFsm
      contMDiff_invFun := hFsm' }
  have hnew : ∀ {B : Set S₁}, B ⊆ A₁ → Φ '' B = E '' B := fun {B} hB =>
    image_congr fun y hy => hFi ⟨hEs (hB hy), hA₁U (hB hy)⟩
  refine ⟨Φ, fun y _ => ?_, (hnew subset_union_left).trans hEa, (hnew subset_union_right).trans hEb,
    fun x hx => ?_⟩
  · show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F y : ℂ →L[ℝ] ℂ).det
    rcases (hFs ▸ hFsu.symm ▸ mem_univ y : y ∈ outer.source ∪ inner.source) with hy | hy
    · rw [(eventuallyEq_of_mem (outer.open_source.mem_nhds hy) hFo).mfderiv_eq]
      obtain ⟨hy1, hy2, hy3⟩ := hy
      have d1 := (hf₁'.contMDiffAt (f₁.open_target.mem_nhds hy1)).mdifferentiableAt (by simp)
      have d2 := (hT.contMDiffAt (T.open_source.mem_nhds hy2)).mdifferentiableAt (by simp)
      have d3 := (hf₂.contMDiffAt (f₂.open_source.mem_nhds hy3)).mdifferentiableAt (by simp)
      refine lt_of_lt_of_eq (mul_pos (hor₂ _ hy3) (lt_of_lt_of_eq
        (mul_pos (hTd _ hy2) (Stab.det_mfderiv_symm_pos f₁ hf₁ hf₁' hor₁ hy1))
          (det_mfderiv_comp d2 d1).symm))
        (det_mfderiv_comp (g := f₂) (f := T ∘ f₁.symm) (x := y) d3 (d2.comp y d1)).symm
    · rw [(eventuallyEq_of_mem (inner.open_source.mem_nhds hy) hFi).mfderiv_eq]
      exact hEd y hy.1
  · -- off the neighbourhood nothing moves
    have hxs : x ∈ f₁.source := hsrc₁ ▸ fun h' => hx (h' ▸ mem_of_mem_nhds hO)
    show F (f₁ x) = f₂ x
    rw [hFo (by rw [hos]; exact f₁.map_source hxs)]
    show f₂ (T (f₁.symm (f₁ x))) = f₂ x
    rw [f₁.left_inv hxs, hTid x fun h' => hx (heO h')]

omit [CompactSpace S] [CompactSpace S₁] in
/-- A sum followed by an orientation preserving diffeomorphism is a sum. -/
theorem trans_diffeomorph [RiemannSurface S'] {α β : Circle → S'} {f : OpenPartialHomeomorph S S'}
    (h : IsTorusSum p α β f) (k : S' ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₁)
    (hk : IsOrientationPreservingOn k univ) :
    IsTorusSum p (k ∘ α) (k ∘ β) (f ≫ₕ k.toHomeomorph.toOpenPartialHomeomorph) where
  lower_isSmoothEmbedding := isSmoothEmbedding_comp_surfaceDiffeomorph k h.lower_isSmoothEmbedding
  upper_isSmoothEmbedding := isSmoothEmbedding_comp_surfaceDiffeomorph k h.upper_isSmoothEmbedding
  inter_eq := by
    obtain ⟨c, hc⟩ := h.inter_eq
    exact ⟨k c, by
      rw [range_comp, range_comp, ← image_inter (show Injective k from k.injective), hc,
        image_singleton]⟩
  transverse s t hst := by
    have hst' : α s = β t := k.injective hst
    rw [MOV.velocity_comp h.lower_isSmoothEmbedding.contMDiff k.contMDiff,
      MOV.velocity_comp h.upper_isSmoothEmbedding.contMDiff k.contMDiff, ← hst']
    exact (MOV.im_conj_mul_apply _ _ _).trans_ne
      (mul_ne_zero (MOV.det_mfderiv_ne_zero k _) (h.transverse s t hst'))
  source_eq := by
    ext x
    simp [h.source_eq]
  target_eq := by
    ext y
    have hy : y ∈ (f ≫ₕ k.toHomeomorph.toOpenPartialHomeomorph).target ↔ k.symm y ∈ f.target :=
      ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    have hmem : ∀ c : Circle → S', y ∈ range (k ∘ c) ↔ k.symm y ∈ range c := fun c =>
      exists_congr fun t => ⟨fun h => h ▸ (k.symm_apply_apply _).symm,
        fun h => (congrArg k h).trans (k.apply_symm_apply y)⟩
    rw [hy, h.target_eq, mem_compl_iff, mem_compl_iff, mem_union, mem_union, hmem, hmem]
  contMDiffOn := k.contMDiff.comp_contMDiffOn (h.contMDiffOn.mono inter_subset_left)
  contMDiffOn_symm := h.contMDiffOn_symm.comp k.symm.contMDiff.contMDiffOn fun x hx => hx.2
  isOrientationPreservingOn x hx := (mul_pos (hk _ (mem_univ _))
    (h.isOrientationPreservingOn x hx.1)).trans_eq (det_mfderiv_comp (g := k) (f := f)
      (k.mdifferentiable (by simp) _) ((h.contMDiffOn.contMDiffAt
        (f.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp))).symm

omit [CompactSpace S] [CompactSpace S₁] in
/-- A sum after an orientation preserving diffeomorphism is a sum. -/
theorem diffeomorph_trans [RiemannSurface S'] {q : S'} {f : OpenPartialHomeomorph S S₁}
    (h : IsTorusSum p α₁ β₁ f) (m : S' ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
    (hm : IsOrientationPreservingOn m univ) (hq : m q = p) :
    IsTorusSum q α₁ β₁ (m.toHomeomorph.toOpenPartialHomeomorph ≫ₕ f) :=
  { h with
    source_eq := by
      ext x
      have hx : x ∈ (m.toHomeomorph.toOpenPartialHomeomorph ≫ₕ f).source ↔ m x ∈ f.source :=
        ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
      rw [hx, h.source_eq, mem_compl_singleton_iff, mem_compl_singleton_iff, ← hq]
      exact (show Injective m from m.injective).ne_iff
    target_eq := by
      rw [← h.target_eq]
      exact inter_eq_left.2 fun _ _ => mem_univ _
    contMDiffOn := h.contMDiffOn.comp m.contMDiff.contMDiffOn fun x hx => hx.2
    contMDiffOn_symm :=
      m.symm.contMDiff.comp_contMDiffOn (h.contMDiffOn_symm.mono inter_subset_left)
    isOrientationPreservingOn := fun x hx => (mul_pos (h.isOrientationPreservingOn _ hx.2)
      (hm x (mem_univ x))).trans_eq (det_mfderiv_comp (g := f) (f := m)
        ((h.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hx.2)).mdifferentiableAt (by simp))
        (m.mdifferentiable (by simp) _)).symm }

end IsTorusSum

end FurtherTheory.FloerNaturality.Placement

end
