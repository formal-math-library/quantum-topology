/-
The genus of a surface which, without two circles crossing once, is another without a point.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Stab.ModelPieces
import Canon.Lemmas.FloerAnalysis.Stab.Proofs.Uniqueness

/-!
# Connected sums with a torus

A closed surface which without two circles crossing once is diffeomorphic, with orientation, to
another without a point is the connected sum of that one with a torus: near the circles both it
and the model have the charts of the crosses, and the germ at the point by which these differ
extends to the punctured surface.  So its genus is one more.

## Main results

* `FloerTheory.BorderedSides.isOfType_of_crossMap`: the genus.
-/

open Set Filter Function Topology Complex HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerTheory.BorderedSides

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {S₁ : Type} [TopologicalSpace S₁] [ChartedSpace ℂ S₁] [RiemannSurface S₁] [CompactSpace S₁]
  {S₂ : Type} [TopologicalSpace S₂] [ChartedSpace ℂ S₂] [RiemannSurface S₂] [CompactSpace S₂]

/-- Two closed surfaces which, without two circles crossing once, are the same surface without
the same point, with orientation, are homeomorphic. -/
theorem nonempty_homeomorph_of_crossMaps {p : X}
    {f₁ : OpenPartialHomeomorph X S₁} {f₂ : OpenPartialHomeomorph X S₂}
    {a b : Circle → S₁} {a' b' : Circle → S₂}
    (hsrc₁ : f₁.source = {p}ᶜ) (htgt₁ : f₁.target = (range a ∪ range b)ᶜ)
    (hf₁ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f₁ f₁.source)
    (hor₁ : IsOrientationPreservingOn f₁ f₁.source)
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b)
    {sa tb : Circle} (hst : a sa = b tb) (hone : range a ∩ range b = {a sa})
    (hcross : (conj (velocity a sa) * velocity b tb).im ≠ 0)
    (hsrc₂ : f₂.source = {p}ᶜ) (htgt₂ : f₂.target = (range a' ∪ range b')ᶜ)
    (hf₂ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f₂ f₂.source)
    (hf₂' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f₂.symm f₂.target)
    (hor₂ : IsOrientationPreservingOn f₂ f₂.source)
    (ha' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a')
    (hb' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b')
    {sa' tb' : Circle} (hst' : a' sa' = b' tb') (hone' : range a' ∩ range b' = {a' sa'})
    (hcross' : (conj (velocity a' sa') * velocity b' tb').im ≠ 0) :
    Nonempty (S₁ ≃ₜ S₂) := by
  classical
  have hcf : ∀ {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
      {c : Circle → T}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      IsCurveFamily (fun _ : Fin 1 => c) ∧
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ) := fun hc =>
    ⟨Diag.isCurveFamily_of_isSmoothEmbedding (fun _ => hc)
        fun i j hij => absurd (Subsingleton.elim i j) hij,
      hc.contMDiff.comp contMDiff_circleExp⟩
  obtain ⟨E, hEs, hE, hE', hEd, hEa, hEb⟩ := Stab.exists_crossGerm
    (hcf ha).1 (hcf hb).1 (hcf ha).2 (hcf hb).2 hst hone hcross
    (hcf ha').1 (hcf hb').1 (hcf ha').2 (hcf hb').2 hst' hone' hcross'
  set A₁ : Set S₁ := range a ∪ range b with hA₁
  set A₂ : Set S₂ := range a' ∪ range b' with hA₂
  have hEA : E '' A₁ = A₂ := by rw [hA₁, hA₂, image_union, hEa, hEb]
  -- read in the old surface it is a germ at the point
  set h : X → X := fun x => f₂.symm (E (f₁ x))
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
  obtain ⟨e, hes, he0, -, he, he', hed, hed'⟩ :=
    Stab.exists_planeParametrisation (p := p) univ_mem
  have hl : ∀ w, e.symm (e w) = w := fun w => e.left_inv (hes ▸ mem_univ w)
  have het : ∀ w, e w ∈ e.target := fun w => e.map_source (hes ▸ mem_univ w)
  have hep : ∀ w, w ≠ 0 → e w ≠ p := fun w hw h0 =>
    hw (by simpa [hl] using congrArg e.symm (h0.trans he0.symm))
  have hpt : p ∈ e.target := he0 ▸ het 0
  obtain ⟨M, hMp, hM, hMgood⟩ : ∃ M : Set X, p ∈ M ∧ IsOpen M ∧
      ∀ x ∈ M, x ≠ p → f₁ x ∈ E.source ∧ h x ∈ e.target := by
    obtain ⟨M, hM, hMo, hpM⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
      (hnear.and (hlim.eventually (e.open_target.mem_nhds hpt))))
    exact ⟨M, hpM, hMo, hM⟩
  set g : ℂ → ℂ := fun w => e.symm (h (e w))
  set W : Set ℂ := e ⁻¹' M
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
    have c3 := (d2.comp w d1)
    have c4 := (d3.comp w c3)
    have c5 := (d4.comp w c4)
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
  obtain ⟨G, hG0, hGg, hGd, hGd', C, hC, hCid⟩ := exists_homeomorph_puncturedGerm
    (hWo.mem_nhds h0W) (fun w hw => (hgd w hw.1 hw.2).1.contDiffWithinAt) hginj
    (fun w hw hw0 => (hgd w (interior_subset hw) hw0).2.1)
    (fun w hw hw0 => (hgd w hw hw0).2.2.1) hglim
  obtain ⟨T, hTs, hTt, -, -, -, hTe, -⟩ :=
    Stab.exists_puncturedImplant e hes he he' hed hed' G hG0 hGd hGd' hC hCid
  rw [he0] at hTs hTt
  obtain ⟨N, hpN, hN, hNeq⟩ : ∃ N : Set X, p ∈ N ∧ IsOpen N ∧
      ∀ x ∈ N, x ≠ p → T x = h x ∧ f₁ x ∈ E.source := by
    obtain ⟨V, hV, hVo, h0V⟩ := eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (hGg.and (eventually_mem_nhdsWithin.and
        (mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds h0W)))))
    refine ⟨e '' V, he0 ▸ mem_image_of_mem e h0V,
      e.isOpen_image_of_subset_source hVo (hes ▸ subset_univ V), ?_⟩
    rintro _ ⟨w, hw, rfl⟩ hwp
    have hw0 : w ≠ 0 := fun e' => hwp (e' ▸ he0)
    obtain ⟨hGw, -, hwW⟩ := hV w hw hw0
    refine ⟨?_, (hMgood _ hwW hwp).1⟩
    rw [hTe, hGw, (hgd w hwW hw0).2.2.2]
  obtain ⟨U, hU, hAU, hUN⟩ := Stab.exists_isOpen_compl_target f₁ hsrc₁ hN hpN
  set inner := E.restrOpen U hU
  set outer := f₁.symm ≫ₕ (T ≫ₕ f₂)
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
  obtain ⟨F, hFs, hFt, -⟩ := Stab.exists_glue outer inner hagree (by
    rintro x hx y hy hxy
    by_cases hyA : y ∈ A₁
    · have : E y ∈ A₂ := hEA ▸ mem_image_of_mem E hyA
      have hmem : outer x ∈ f₂.target := hot ▸ outer.map_source hx
      rw [hxy, htgt₂] at hmem
      exact absurd this hmem
    · have hyo : y ∈ outer.source := by rw [hos, htgt₁]; exact hyA
      exact outer.injOn hx hyo (hxy.trans (hagree ⟨hyo, hy⟩).symm))
  refine ⟨F.toHomeomorphOfSourceEqUnivTargetEqUniv ?_ ?_⟩
  · rw [hFs, hos, htgt₁]
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ A₁
    exacts [Or.inr ⟨hEs hy, hA₁U hy⟩, Or.inl hy]
  · rw [hFt, hot, htgt₂]
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ A₂
    · rw [← hEA] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact Or.inr (inner.map_source ⟨hEs hx, hA₁U hx⟩)
    · exact Or.inl hy

open Stab in
/-- **A surface which without two circles crossing once is one of genus `g` without a point has
genus `g + 1`.** -/
theorem isOfType_of_crossMap {g : ℕ} (hX : Surface.IsOfType X g 0 0)
    {p : X} {f : OpenPartialHomeomorph X S₁} {a b : Circle → S₁}
    (hsrc : f.source = {p}ᶜ) (htgt : f.target = (range a ∪ range b)ᶜ)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source)
    (hor : IsOrientationPreservingOn f f.source)
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b)
    {sa tb : Circle} (hst : a sa = b tb) (hone : range a ∩ range b = {a sa})
    (hcross : (conj (velocity a sa) * velocity b tb).im ≠ 0) :
    Surface.IsOfType S₁ (g + 1) 0 0 := by
  obtain ⟨c, rfl, hc, -⟩ := exists_coordinates (X := X) isOpen_univ (mem_univ p)
  obtain ⟨f₂, hsrc₂, htgt₂, -, hf₂, hf₂', hor₂⟩ := exists_stabilisation_map c hc
  have hT := isOfType_modelSurface c hX
  have := hT.compactSpace
  have := hT.t2Space
  have hin : ∀ y, y ∉ (torusCoordinates.coord 0).source → y ∈ (newMap c).source := fun y hy => by
    rw [newMap_source c hc]; exact notMem_small_disc torusCoordinates hy
  have hls : ∀ s, velocity torusLower s = 1 := AngleTorus.deriv_chartAt_fst 1
  have hus : ∀ s, velocity torusUpper s = Complex.I := AngleTorus.deriv_chartAt_snd 1
  have ha' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (newMap c ∘ torusLower) :=
    isSmoothEmbedding_comp_piece _ (contMDiffOn_newMap c).1
      (fun t => hin _ (mk_notMem_torusCoord_source t).1) (fun _ _ h => congrArg Prod.fst h)
      (AngleTorus.contMDiff_fst 1) fun s => by
        rw [velocity_newMap_comp c hc (a := torusLower) fun t => (mk_notMem_torusCoord_source t).1]
        exact (hls s).trans_ne one_ne_zero
  have hb' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (newMap c ∘ torusUpper) :=
    isSmoothEmbedding_comp_piece _ (contMDiffOn_newMap c).1
      (fun t => hin _ (mk_notMem_torusCoord_source t).2) (fun _ _ h => congrArg Prod.snd h)
      (AngleTorus.contMDiff_snd 1) fun s => by
        rw [velocity_newMap_comp c hc (a := torusUpper) fun t => (mk_notMem_torusCoord_source t).2]
        exact (hus s).trans_ne Complex.I_ne_zero
  obtain ⟨e⟩ := nonempty_homeomorph_of_crossMaps (a' := newMap c ∘ torusLower)
    (b' := newMap c ∘ torusUpper) (sa' := 1) (tb' := 1) hsrc htgt hf hor ha hb hst hone hcross
    hsrc₂ (by rw [htgt₂, range_comp, range_comp]) hf₂ hf₂' hor₂ ha' hb' rfl
    (by
      rw [range_comp, range_comp, ← InjOn.image_inter (newMap c).injOn
          (fun y hy => torusCircles_subset_source c hc (Or.inl hy))
          (fun y hy => torusCircles_subset_source c hc (Or.inr hy)),
        range_torusLower_inter_range_torusUpper, image_singleton]
      rfl)
    (by
      rw [velocity_newMap_comp c hc (a := torusLower) fun t => (mk_notMem_torusCoord_source t).1,
        velocity_newMap_comp c hc (a := torusUpper) fun t => (mk_notMem_torusCoord_source t).2,
        hls, hus]
      simp)
  exact hT.of_homeomorph e.symm

end FloerTheory.BorderedSides

end
