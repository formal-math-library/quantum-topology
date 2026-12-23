/-
Strips about arcs near those of a contact diagram.
-/
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.ContactArcs
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.ThinFrame
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram

/-!
# Strips near the arcs of a contact diagram

The page of a contact diagram has a system of strips, smooth and straight in the tubes about the
binding, whose middles are near the arcs of the diagram and cut the page into a disc.

## Main results

* `FurtherProofs.ContactClass.IsContactBook.exists_nearStrips`: the strips.
-/

open Set Function Filter Topology FarFloer.Contact FloerAnalysis FloerAnalysis.Contact HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (arc)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {π : M → ℂ} {H : ℝ → M ≃ₜ M} {D : AnalyticDiagram (-o)} {F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M}
  {T : Knot.Tube L} {δ : ℝ} {κ : Type*} {E : κ → ℝ × ℝ → M}

namespace IsContactBook

/-- The strips of the page on the surface of the diagram. -/
theorem comp_stripMap (h : IsContactBook L π H D F) (hE : IsStripSystem π T δ E) (i : κ) :
    MapsTo (E i) (Icc 0 1 ×ˢ Icc (-1) 1) (range D.inclusion) ∧
      ∀ w ∈ closedStrip, D.inclusion (stripMap D.inclusion (E i) w) = E i (w.re, w.im) := by
  have h1 : MapsTo (E i) (Icc 0 1 ×ˢ Icc (-1) 1) (range D.inclusion) := fun p hp => by
    rw [h.range_inclusion]
    by_cases hB : E i p ∈ ⋃ j, range (L j)
    · exact Or.inl (Or.inl hB)
    · have h2 := (strip_mem_binding_iff hE i hp).not.1 hB
      rw [not_or] at h2
      exact Or.inl (Or.inr (hE.mem_page i p
        ⟨⟨hp.1.1.lt_of_ne (Ne.symm h2.1), hp.1.2.lt_of_ne h2.2⟩, hp.2⟩))
  exact ⟨h1, fun w hw => FloerAnalysis.Contact.comp_stripMap h1 hw⟩

/-- On the surface the strips are smooth and immersed. -/
theorem contMDiffAt_stripMap (h : IsContactBook L π H D F) (hE : IsStripSystem π T δ E) (i : κ)
    {w : ℂ} (hw : w ∈ openStrip) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (stripMap D.inclusion (E i)) w ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (stripMap D.inclusion (E i)) w) := by
  have hS := D.isDiagram.complexStructure
  have hmem : (Complex.equivRealProdCLM w) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := ⟨hw.1, hw.2⟩
  have h1 : D.inclusion ∘ stripMap D.inclusion (E i) =ᶠ[𝓝 w] E i ∘ Complex.equivRealProdCLM := by
    filter_upwards [isOpen_openStrip.mem_nhds hw] with v hv
    exact (h.comp_stripMap hE i).2 v (openStrip_subset_closedStrip hv)
  have h2 := (hE.contMDiffOn i).contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem)
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ Complex.equivRealProdCLM w :=
    Complex.equivRealProdCLM.contDiff.contMDiff w
  have h4 := (h2.comp w h3).congr_of_eventuallyEq h1
  have h5 := Manifold.contMDiffAt_of_immersion_comp hS.contMDiff hS.isEmbedding.isInducing
    (hS.injective_mfderiv _) h4
  refine ⟨h5, ?_⟩
  have h6 := mfderiv_comp w (hS.contMDiff.mdifferentiableAt (by simp))
    (h5.mdifferentiableAt (by simp))
  rw [h1.mfderiv_eq, mfderiv_comp w (h2.mdifferentiableAt (by simp))
    (h3.mdifferentiableAt (by simp))] at h6
  have h7 : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) Complex.equivRealProdCLM w) := by
    rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    exact Complex.equivRealProdCLM.injective
  exact Injective.of_comp (f := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D.inclusion _) (by
    have h8 := (hE.mfderiv_injective i _ hmem).comp h7
    intro v v' hv
    exact h8 ((DFunLike.congr_fun h6 v).trans (hv.trans (DFunLike.congr_fun h6 v').symm)))

/-- **Strips about near arcs**, on the surface. -/
theorem isNearArcs (h : IsContactBook L π H D F) (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {E : Fin (D.genus + 1 - 1) → ℝ × ℝ → M} (hE : IsStripSystem π T δ E)
    {θ : Fin (D.genus + 1 - 1) → ℝ → ℝ} (hθ : ∀ i, ContDiffOn ℝ ∞ (θ i) (Icc 0 1))
    (hEθ : ∀ i, ∀ s ∈ Icc (1 / 4 : ℝ) (3 / 4),
      E i (s, 0) = D.inclusion (D.upper i (Circle.exp (θ i s))))
    (hhalf : ∀ i, E i (1 / 2, 0) = F i (1 / 2, 0))
    (hEF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∃ w ∈ closedStrip, (w.im = 0 ∨ w ∈ endBox) ∧
      F i (w.re, w.im) = E i (s, 0))
    (hFE : ∀ i, ∀ᶠ s in 𝓝 (1 / 2 : ℝ), ∃ t ∈ Icc (0 : ℝ) 1, E i (t, 0) = F i (s, 0)) :
    IsNearArcs D.upper (fun i => stripMap D.inclusion (F i))
      fun i => stripMap D.inclusion (E i) := by
  have hS := D.isDiagram.complexStructure
  have hinj := hS.isEmbedding.injective
  obtain ⟨hP, hι⟩ := h.isPage
  have hmid : ((1 / 2 : ℝ) : ℂ) ∈ openStrip := ⟨by norm_num, by norm_num⟩
  have hcoe : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; rfl
  have hline : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) ∈ closedStrip := fun s hs =>
    ⟨by simpa using hs, by simp⟩
  have hEι : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, D.inclusion (stripMap D.inclusion (E i) s) = E i (s, 0) :=
    fun i s hs => by simpa using (h.comp_stripMap hE i).2 s (hline s hs)
  refine
    { continuousOn := fun i => continuousOn_stripMap hS.isEmbedding (h.comp_stripMap hE i).1
        (hE.continuousOn i)
      injOn := fun i => injOn_stripMap (h.comp_stripMap hE i).1 (hE.injOn i)
      disjoint := fun i j hij => Set.disjoint_left.2 ?_
      contMDiffAt := fun i => (isOpen_openStrip.eventually_mem hmid).mono fun w hw =>
        (h.contMDiffAt_stripMap hE i hw).1
      injective_mfderiv := fun i => (h.contMDiffAt_stripMap hE i hmid).2
      hasLocalDegree := fun i => ?_
      apply_half := fun i => hinj ?_
      exists_angle := fun i => ⟨θ i, ?_, ?_⟩
      eventually_mem := fun i => ?_
      midLine_subset := fun i => ?_ }
  · rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, he⟩
    have h1 := congrArg D.inclusion he
    rw [(h.comp_stripMap hE i).2 w hw, (h.comp_stripMap hE j).2 v hv] at h1
    exact Set.disjoint_left.1 (hE.disjoint hij) ⟨(w.re, w.im), ⟨hw.1, hw.2⟩, rfl⟩
      ⟨(v.re, v.im), ⟨hv.1, hv.2⟩, h1⟩
  · obtain ⟨hT₁, hT₂⟩ := tube_mem_halfBook_iff hπ
    rw [← h.lowerBody_eq] at hT₁
    rw [← h.upperBody_eq] at hT₂
    obtain ⟨j, t, k, m, hk, -, -, he⟩ := hE.exists_end_one i
    rw [hcoe]
    refine hasLocalDegree_stripMap hT hS hπ hT₁ hT₂ (h.comp_stripMap hE i).1 (hE.continuousOn i)
      (hE.injOn i) (image_subset_iff.2 fun p hp => hE.mem_page i p hp) (φ := fun u => t + k * u)
      (j := j) (fun u _ v _ huv => by nlinarith) fun u hu => ?_
    rw [he 1 ⟨sub_le_self _ hE.pos.le, le_rfl⟩ u hu, ← T.core]
    simp
  · rw [hEι i _ (by norm_num), hhalf, hι i _ (by norm_num [closedStrip])]
    norm_num
  · exact ((hθ i).contDiffAt (Icc_mem_nhds (by norm_num) (by norm_num))).differentiableAt (by simp)
  · filter_upwards [Icc_mem_nhds (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 3 / 4 by norm_num)] with s hs
    exact hinj ((hEι i s ⟨le_trans (by norm_num) hs.1, hs.2.trans (by norm_num)⟩).trans
        (hEθ i s hs))
  · have h1 : ∀ᶠ w in 𝓝 (1 / 2 : ℂ), w ∈ openStrip ∧
        ∃ t ∈ Icc (0 : ℝ) 1, E i (t, 0) = F i (w.re, 0) :=
      (isOpen_openStrip.eventually_mem (hcoe ▸ hmid)).and
        ((Complex.continuous_re.continuousAt (x := (1 / 2 : ℂ))).eventually (by
          simpa using hFE i))
    obtain ⟨V, hV, hVo, hmidV⟩ := mem_nhds_iff.1 h1
    have hVs : V ⊆ closedStrip := fun w hw => openStrip_subset_closedStrip (hV hw).1
    filter_upwards [(isOpen_image_plane hVo ((hP.continuousOn i (mem_univ i)).mono hVs)
      ((hP.injOn i (mem_univ i)).mono hVs)).mem_nhds ⟨_, hmidV, rfl⟩]
    rintro _ ⟨w, hw, rfl⟩ hwb
    obtain ⟨hwo, t, ht, he⟩ := hV hw
    refine ⟨(t : ℂ), ⟨hline t ht, by simp⟩, hinj ?_⟩
    rw [hEι i t ht, he, hι i w (hVs hw), (hP.mem_upper_iff (mem_univ i) hwo).1 hwb]
  · rintro _ ⟨w, ⟨hw, hw0⟩, rfl⟩
    obtain ⟨v, hv, hv', he⟩ := hEF i w.re hw.1
    have h1 : stripMap D.inclusion (E i) w = stripMap D.inclusion (F i) v := hinj (by
      rw [(h.comp_stripMap hE i).2 w hw, hι i v hv, he, hw0])
    rw [h1]
    refine hv'.imp (fun h0 => ?_) fun h0 => ⟨v, h0, rfl⟩
    obtain ⟨u, hu⟩ := (h.range_upper i).ge (Or.inl ⟨v.re, hv.1, rfl⟩)
    exact ⟨u, hinj (hu.trans (by rw [hι i v hv, h0]))⟩

/-- **Strips near the arcs of a contact diagram**, in a given neighbourhood `U` of the arcs. -/
theorem exists_nearStrips [CompactSpace M] (h : IsContactBook L π H D F)
    (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {U : Set M} (hU : IsOpen U)
    (hFU : ∀ i, arc (F i) ⊆ U) :
    ∃ (δ : ℝ) (E : Fin (D.genus + 1 - 1) → ℝ × ℝ → M), IsStripSystem π T δ E ∧
      (∀ i, E i '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ U) ∧
      Nonempty (↥(({q | π q = -1} \ ⋃ i, range (L i)) \ ⋃ i, arc (E i)) ≃ₜ
        Metric.ball (0 : ℂ) 1) ∧
      IsNearArcs D.upper (fun i => stripMap D.inclusion (F i))
        fun i => stripMap D.inclusion (E i) := by
  choose θ c hθ hc hend hcU hcθ hc0 hc1 hhalf hcF hFc using fun i =>
    h.exists_nearArc hπ i hU (hFU i)
  have hcF' : ∀ i, c i '' Icc 0 1 ⊆ F i '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
    rintro i _ ⟨s, hs, rfl⟩
    obtain ⟨w, hw, -, he⟩ := hcF i s hs
    exact ⟨(w.re, w.im), ⟨hw.1, hw.2⟩, he⟩
  -- disjoint rooms for the arcs
  obtain ⟨V, hV, hVd⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun i => 𝓝ˢ (c i '' Icc 0 1))
    fun i j hij => (SeparatedNhds.of_isCompact_isCompact
      (isCompact_Icc.image_of_continuousOn (hc i).continuousOn)
      (isCompact_Icc.image_of_continuousOn (hc j).continuousOn)
      ((h.isArcBasis.2.1 hij).mono (hcF' i) (hcF' j))).disjoint_nhdsSet
  obtain ⟨δ, E, hE, hEc, hEV⟩ := exists_isStripSystem_of_arcs hT h.isOpenBook.1 hπ hc hend
    (W := fun i => interior (V i) ∩ U) (fun i => isOpen_interior.inter hU)
    (fun i => subset_inter (subset_interior_iff_mem_nhdsSet.2 (hV i)) (hcU i)) fun i j hij =>
      (hVd hij).mono (inter_subset_left.trans interior_subset)
        (inter_subset_left.trans interior_subset)
  have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  refine ⟨δ, E, hE, fun i => (hEV i).trans inter_subset_right, ?_, h.isNearArcs hT hπ hE hθ (fun i s hs => ?_)
    (fun i => (hEc i _ h2).trans (hhalf i)) (fun i s hs => ?_) fun i => ?_⟩
  · rw [iUnion_congr fun i => show arc (E i) = c i '' Icc 0 1 from image_congr (hEc i)]
    exact h.nonempty_disc hc hc0 hc1 hcF
  · rw [hEc i s ⟨le_trans (by norm_num) hs.1, hs.2.trans (by norm_num)⟩, hcθ i s hs]
  · rw [hEc i s hs]
    exact hcF i s hs
  · filter_upwards [hFc i] with s ⟨t, ht, he⟩
    exact ⟨t, ht, (hEc i t ht).trans he⟩

end IsContactBook

end FurtherProofs.ContactClass
