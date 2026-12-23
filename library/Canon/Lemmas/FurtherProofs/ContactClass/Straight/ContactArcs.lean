/-
Smooth arcs with straight ends near the arcs of a contact diagram.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.ArcStrips
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.CircleArc
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.ContactBook
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.PageRoom
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.PageStrips
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.StripArcs

/-!
# Arcs near those of a contact diagram

The arcs of a contact diagram are smooth off their ends only.  They are changed near the ends, in
their strips, to smooth arcs that arrive at the binding along radii of the tubes.

## Main results

* `FurtherProofs.ContactClass.IsContactBook.exists_nearArc`: the arcs.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Contact HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (arc)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {π : M → ℂ} {H : ℝ → M ≃ₜ M} {D : AnalyticDiagram (-o)} {F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M}

namespace IsContactBook

/-- The strips are open in the closed page, off their sides. -/
theorem eventually_mem_strip (h : IsContactBook L π H D F) (i : Fin (D.genus + 1 - 1)) {w : ℂ}
    (hw : w ∈ closedStrip) (hw1 : |w.im| < 1) {U : Set ℂ} (hU : U ∈ 𝓝 w) :
    ∀ᶠ y in 𝓝 (F i (w.re, w.im)), y ∈ openPage L π →
      y ∈ (fun v : ℂ => F i (v.re, v.im)) '' (U ∩ closedStrip) := by
  obtain ⟨hP, hι⟩ := h.isPage
  have hmem : ∀ v ∈ closedStrip, F i (v.re, v.im) ∈ openPage L π ↔ v.re ∈ Ioo (0 : ℝ) 1 :=
    fun v hv => by rw [← hι i v hv]; exact hP.mem_iff i (mem_univ i) v hv
  have hturn := fun q => (halfTurn_mem_openPage_iff h.isPageTurn q).1
  refine ContactClass.eventually_mem_strip (P := openPage L π) (G := fun v => F i (v.re, v.im))
    (K := H Real.pi) D.isDiagram.complexStructure.isEmbedding
    ((h.isArcBasis.1 i).1.comp (by fun_prop) fun v hv => ⟨hv.1, hv.2⟩) (fun v hv v' hv' he => ?_)
    (fun v hv => ⟨_, hι i v hv⟩) hmem (fun q hq => h.range_inclusion ▸ Or.inl (Or.inr hq))
    (H Real.pi).continuous (H Real.pi).injective (fun v hv hre => ?_) (fun v hv hre => ?_) hw hw1 hU
  · exact hP.injOn i (mem_univ i) hv hv' (D.isDiagram.complexStructure.isEmbedding.injective (by
      rw [hι i v hv, hι i v' hv']
      exact he))
  · have h1 := (hturn _).2 ((hmem v hv).2 hre)
    refine ⟨h.range_inclusion ▸ Or.inr h1, fun h2 => ?_⟩
    have h3 : -π _ = -1 := h1.1
    rw [show π _ = -1 from h2.1] at h3
    norm_num at h3
  · exact h.isPageTurn.2.2.1 _ _ (by_contra fun h1 =>
      hre ((hmem v hv).1 ⟨(strip_mem h.isArcBasis i hv).resolve_right h1, h1⟩))

/-- **A smooth arc with straight ends near an arc of a contact diagram.**  It runs along the upper
circle off the ends of the strip, in a given neighbourhood `U` of the arc. -/
theorem exists_nearArc (h : IsContactBook L π H D F) {T : Knot.Tube L}
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) (i : Fin (D.genus + 1 - 1))
    {U : Set M} (hU : IsOpen U) (hFU : arc (F i) ⊆ U) :
    ∃ (θ : ℝ → ℝ) (c : ℝ → M), ContDiffOn ℝ ∞ θ (Icc 0 1) ∧ IsPageArc L π c ∧
      (∃ δ > 0, HasStraightEnds T δ c) ∧ c '' Icc 0 1 ⊆ U ∧
      (∀ s ∈ Icc (1 / 4 : ℝ) (3 / 4), c s = D.inclusion (D.upper i (Circle.exp (θ s)))) ∧
      c 0 = F i (0, 0) ∧ c 1 = F i (1, 0) ∧ c (1 / 2) = F i (1 / 2, 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∃ w ∈ closedStrip, (w.im = 0 ∨ w ∈ endBox) ∧
        F i (w.re, w.im) = c s) ∧
      ∀ᶠ s in 𝓝 (1 / 2 : ℝ), F i (s, 0) ∈ c '' Icc 0 1 := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    norm_num
  have hbox : ∀ s ∈ Icc (0 : ℝ) 1, ((s, (0 : ℝ)) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun s hs => ⟨hs, by norm_num⟩
  obtain ⟨hc, hi, hp, -⟩ := h.isArcBasis.1 i
  have hfc : ContinuousOn (fun s => F i (s, 0)) (Icc 0 1) := hc.comp (by fun_prop) hbox
  have hB : F i (0, 0) ∈ ⋃ j, range (L j) ∧ F i (1, 0) ∈ ⋃ j, range (L j) := by
    obtain ⟨-, -, -, ⟨j, φ, -, hj⟩, k, ψ, -, hk⟩ := h.isArcBasis.1 i
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    exact ⟨mem_iUnion.2 ⟨k, ψ 0, by simpa using (hk 0 h0).symm⟩,
      mem_iUnion.2 ⟨j, φ 0, (hj 0 h0).symm⟩⟩
  -- the arc along the circle
  obtain ⟨θ, hθ, hβ, himg, hβ0, hβ1, hβ2⟩ := exists_isPageArc_of_circle (π := π) (L := L)
    (D.isDiagram.upper_isSmoothEmbedding i) hfc (fun s hs t ht hst =>
      congrArg Prod.fst (hi (hbox s hs) (hbox t ht) hst))
    (fun q hq => (h.range_upper i).ge (Or.inl hq)) fun s hs => hp ⟨(s, 0), ⟨hs, by norm_num⟩, rfl⟩
  set β : ℝ → M := fun s => D.inclusion (D.upper i (Circle.exp (θ s))) with hβdef
  -- room about the ends
  have hend : ∀ s : ℝ, s = 0 ∨ s = 1 → ∃ W, IsOpen W ∧ F i (s, 0) ∈ W ∧ ∀ y ∈ W,
      y ∈ openPage L π → ∃ w ∈ endBox, F i (w.re, w.im) = y := fun s hs => by
    have hU : {v : ℂ | |v.im| < 1 / 2 ∧ (v.re < 1 / 4 ∨ 3 / 4 < v.re)} ∈ 𝓝 (s : ℂ) := by
      refine IsOpen.mem_nhds ((isOpen_lt Complex.continuous_im.abs continuous_const).inter
        ((isOpen_lt Complex.continuous_re continuous_const).union
          (isOpen_lt continuous_const Complex.continuous_re))) ?_
      rcases hs with rfl | rfl <;> norm_num
    have h1 := h.eventually_mem_strip i (w := (s : ℂ))
      ⟨by rcases hs with rfl | rfl <;> simp, by simp⟩ (by simp) hU
    obtain ⟨W, hW, hWo, hsW⟩ := mem_nhds_iff.1 h1
    refine ⟨W, hWo, by simpa using hsW, fun y hy hyP => ?_⟩
    obtain ⟨w, ⟨⟨hw1, hw2⟩, hw⟩, he⟩ := hW hy hyP
    exact ⟨w, ⟨hw, hw1.le, hw2.imp le_of_lt le_of_lt⟩, he⟩
  obtain ⟨W₀, hW₀, h0W, hW₀P⟩ := hend 0 (Or.inl rfl)
  obtain ⟨W₁, hW₁, h1W, hW₁P⟩ := hend 1 (Or.inr rfl)
  obtain ⟨c, δ, k₁, k₀, t₁, t₀, j₁, j₀, hcp, hδ, -, hk₁, hk₀, hc1, hc0, hcβ0, hcβ1, hcβ, hcW⟩ :=
    hβ.exists_straight_ends hπ (hβ0 ▸ hB.1) (hβ1 ▸ hB.2) (η := 1 / 4) (by norm_num)
      ((hW₀.union hW₁).inter hU) ⟨Or.inl (hβ0 ▸ h0W), hβ0 ▸ hFU ⟨0, h01.1, rfl⟩⟩
      ⟨Or.inr (hβ1 ▸ h1W), hβ1 ▸ hFU ⟨1, h01.2.1, rfl⟩⟩
  refine ⟨θ, c, hθ, hcp, ⟨δ, hδ, k₁, k₀, t₁, t₀, j₁, j₀, hk₁, hk₀, hc1, hc0⟩, ?_, fun s hs =>
    hcβ s ⟨hs.1, by linarith [hs.2]⟩, hcβ0.trans hβ0, hcβ1.trans hβ1,
    (hcβ _ (by norm_num)).trans hβ2, fun s hs => ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact (hcW s hs).elim (fun he => he ▸ hFU (himg.le (mem_image_of_mem _ hs))) fun h => h.2
  · have hline : β s = c s → ∃ w ∈ closedStrip, (w.im = 0 ∨ w ∈ endBox) ∧
        F i (w.re, w.im) = c s := fun he => by
      obtain ⟨t, ht, hts⟩ := himg.le (mem_image_of_mem _ hs)
      exact ⟨(t : ℂ), ⟨by simpa using ht, by simp⟩, Or.inl (by simp), by
        rw [← he, Complex.ofReal_re, Complex.ofReal_im]
        exact hts⟩
    rcases hcW s hs with he | hsW
    · exact hline he.symm
    · rcases hs.1.eq_or_lt with rfl | hs0
      · exact hline hcβ0.symm
      rcases hs.2.eq_or_lt with rfl | hs1
      · exact hline hcβ1.symm
      obtain ⟨w, hw, he⟩ := hsW.1.elim (fun h => hW₀P _ h (hcp.mem_page s ⟨hs0, hs1⟩)) fun h =>
        hW₁P _ h (hcp.mem_page s ⟨hs0, hs1⟩)
      exact ⟨w, hw.1, Or.inr hw, he⟩
  · have hK : IsCompact (β '' (Icc 0 1 \ Ioo (1 / 4) (3 / 4))) :=
      (isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (hβ.continuousOn.mono sdiff_subset)
    have hN : F i (1 / 2, 0) ∉ β '' (Icc 0 1 \ Ioo (1 / 4) (3 / 4)) := by
      rintro ⟨s, hs, he⟩
      refine hs.2 ?_
      rw [hβ.injOn hs.1 h01.2.2 (he.trans hβ2.symm)]
      norm_num
    have h1 : ContinuousAt (fun s => F i (s, 0)) (1 / 2) :=
      hfc.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [h1.eventually_mem (hK.isClosed.isOpen_compl.mem_nhds hN),
      Icc_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)]
      with s hs hs1
    obtain ⟨t, ht, he⟩ := himg.ge (mem_image_of_mem _ hs1)
    have ht' : t ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by_contra fun h2 => hs ⟨t, ⟨ht, h2⟩, he⟩
    exact ⟨t, ht, (hcβ t ⟨ht'.1.le, by linarith [ht'.2]⟩).trans he⟩

/-- **The near arcs cut the page into a disc.** -/
theorem nonempty_disc (h : IsContactBook L π H D F) {c : Fin (D.genus + 1 - 1) → ℝ → M}
    (hc : ∀ i, IsPageArc L π (c i)) (h0 : ∀ i, c i 0 = F i (0, 0)) (h1 : ∀ i, c i 1 = F i (1, 0))
    (hcF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∃ w ∈ closedStrip, (w.im = 0 ∨ w ∈ endBox) ∧
      F i (w.re, w.im) = c i s) :
    Nonempty (↥(({q | π q = -1} \ ⋃ i, range (L i)) \ ⋃ i, c i '' Icc 0 1) ≃ₜ
      Metric.ball (0 : ℂ) 1) := by
  have he := D.isDiagram.complexStructure.isEmbedding
  obtain ⟨hP, hι⟩ := h.isPage
  set G := fun i => stripMap D.inclusion (F i) with hG
  have hGi : ∀ i, InjOn (G i) closedStrip := fun i => hP.injOn i (mem_univ i)
  have hGc : ∀ i, ContinuousOn (G i) closedStrip := fun i => hP.continuousOn i (mem_univ i)
  have hGo : ∀ i, IsOpen (G i '' openStrip) := fun i => isOpen_image_plane isOpen_openStrip
    ((hGc i).mono openStrip_subset_closedStrip) ((hGi i).mono openStrip_subset_closedStrip)
  -- the arcs in the strips
  have harc : ∀ i, ∃ γ : Set ℂ, Jordan.IsArc γ 0 1 ∧ γ ⊆ openStrip ∪ {0, 1} ∧
      D.inclusion '' (G i '' γ) = c i '' Icc 0 1 := fun i => by
    have : Nonempty closedStrip := ⟨⟨0, by simp [closedStrip]⟩⟩
    choose! g hg using fun s (hs : s ∈ Icc (0 : ℝ) 1) =>
      show ∃ w : closedStrip, (w.1.im = 0 ∨ w.1 ∈ endBox) ∧ D.inclusion (G i w) = c i s from by
        obtain ⟨w, hw, hw', he⟩ := hcF i s hs
        exact ⟨⟨w, hw⟩, hw', (hι i w hw).trans he⟩
    have : CompactSpace closedStrip := isCompact_iff_compactSpace.1 isCompact_closedStrip
    have hemb : IsEmbedding (closedStrip.domRestrict (G i)) :=
      ((hGc i).domRestrict.isClosedEmbedding (injOn_iff_injective.1 (hGi i))).isEmbedding
    have hgc : ContinuousOn g (Icc 0 1) := (he.comp hemb).isInducing.continuousOn_iff.2
      ((hc i).continuousOn.congr fun s hs => (hg s hs).2)
    have hval : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ closedStrip, c i s = F i (w.re, w.im) →
        (g s : ℂ) = w := fun s hs w hw hsw =>
      hGi i (g s).2 hw (he.injective ((hg s hs).2.trans (hsw.trans (hι i w hw).symm)))
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have hg0 : (g 0 : ℂ) = 0 := hval 0 h01.1 0 (by simp [closedStrip]) (h0 i)
    have hg1 : (g 1 : ℂ) = 1 := hval 1 h01.2 1 (by simp [closedStrip]) (h1 i)
    refine ⟨(fun s => (g s : ℂ)) '' Icc 0 1, ⟨_, continuous_subtype_val.comp_continuousOn hgc,
      fun s hs t ht hst => (hc i).injOn hs ht ?_, rfl, hg0, hg1⟩, ?_, ?_⟩
    · rw [← (hg s hs).2, ← (hg t ht).2]
      exact congrArg (fun w => D.inclusion (G i w)) hst
    · rintro _ ⟨s, hs, rfl⟩
      rcases hs.1.eq_or_lt with rfl | hs0
      · exact Or.inr (Or.inl hg0)
      rcases hs.2.eq_or_lt with rfl | hs1
      · exact Or.inr (Or.inr hg1)
      refine Or.inl ⟨(hP.mem_iff i (mem_univ i) _ (g s).2).1 ?_, ?_⟩
      · rw [mem_preimage, (hg s hs).2]
        exact (hc i).mem_page s ⟨hs0, hs1⟩
      · rcases (hg s hs).1 with h2 | h2
        · rw [mem_preimage, h2]
          norm_num
        · exact abs_lt.1 (h2.2.1.trans_lt (by norm_num))
    · rw [image_image, image_image]
      exact image_congr fun s hs => (hg s hs).2
  choose γ hγ hγs hγc using harc
  obtain ⟨Φ, hΦ, hΦγ⟩ := exists_homeomorph_image_midLine hGc hGi
    (fun i j hij => hP.disjoint (mem_univ i) (mem_univ j) hij) hGo hγ hγs
  -- the page stays
  set Q := D.inclusion ⁻¹' openPage L π with hQ
  have hUQ : ∀ i, G i '' openStrip ⊆ Q := by
    rintro i _ ⟨w, hw, rfl⟩
    exact (hP.mem_iff i (mem_univ i) w (openStrip_subset_closedStrip hw)).2 hw.1
  have hΦQ : Φ '' Q = Q := by
    have h2 : ∀ x, Φ x ∈ Q ↔ x ∈ Q := fun x => by
      by_cases hx : ∀ i, x ∉ G i '' openStrip
      · rw [hΦ x hx]
      · obtain ⟨i, hi⟩ := not_forall_not.1 hx
        refine iff_of_true ?_ (hUQ i hi)
        by_contra hn
        have h3 := hΦ (Φ x) fun j hj => hn (hUQ j hj)
        exact hn (by rw [Φ.injective h3]; exact hUQ i hi)
    exact Subset.antisymm (image_subset_iff.2 fun x hx => (h2 x).2 hx) fun x hx =>
      ⟨Φ.symm x, (h2 _).1 (by rwa [Φ.apply_symm_apply]), Φ.apply_symm_apply x⟩
  have hΦA : Φ '' (Q \ ⋃ i, G i '' midLine) = Q \ ⋃ i, G i '' γ i := by
    rw [image_sdiff Φ.injective, hΦQ, image_iUnion, iUnion_congr hΦγ]
  have hPr : openPage L π ⊆ range D.inclusion := fun q hq => h.range_inclusion ▸ Or.inl (Or.inr hq)
  have hB : D.inclusion '' (Q \ ⋃ i, G i '' γ i) =
      ({q | π q = -1} \ ⋃ i, range (L i)) \ ⋃ i, c i '' Icc 0 1 := by
    rw [image_sdiff he.injective, image_iUnion, iUnion_congr hγc, image_preimage_eq_of_subset hPr]
    rfl
  obtain ⟨e⟩ := h.isArcBasis.2.2
  rw [← hB, ← hΦA]
  exact ⟨(he.homeomorphImage _).symm.trans ((Φ.image _).symm.trans ((he.homeomorphImage _).trans
    ((Homeomorph.setCongr (image_sdiff_midLine he.injective hPr hι)).trans e)))⟩

end IsContactBook

end FurtherProofs.ContactClass
