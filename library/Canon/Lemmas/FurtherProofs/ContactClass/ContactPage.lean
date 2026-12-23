/-
The page of a contact diagram.
-/
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.FurtherProofs.ContactClass.Page
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.OffStrips

/-!
# The page of a contact diagram

The page of angle `π` of the open book of a contact diagram is a page of its Heegaard surface,
with the strips of the arc basis, and the distinguished generator consists of their middles.

## Main results

* `FurtherProofs.ContactClass.isPage_of_graphs`: the page of a diagram of an open book whose
  circles lie over graphs in the strips of an arc basis.
* `FurtherProofs.ContactClass.isPage_of_isPageTurn`: the page, from the data of the diagram.
* `FurtherProofs.ContactClass.exists_isPage`: the same for a contact diagram.
-/

open Set Function Filter Metric FloerAnalysis FloerAnalysis.Contact HeegaardFloer
open scoped Topology Manifold ContDiff

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram (-o)}
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The page of a surface off the middle lines of its strips, seen in the manifold. -/
theorem image_sdiff_midLine {S : Type*} {ι : S → M} (hι : Injective ι) {P : Set M}
    (hP : P ⊆ range ι) {d : ℕ} {F : Fin d → ℝ × ℝ → M} {G : Fin d → ℂ → S}
    (hG : ∀ i, ∀ w ∈ closedStrip, ι (G i w) = F i (w.re, w.im)) :
    ι '' (ι ⁻¹' P \ ⋃ i, G i '' midLine) = P \ ⋃ i, IsContactDiagram.arc (F i) := by
  apply Subset.antisymm
  · rintro _ ⟨q, ⟨hqP, hq⟩, rfl⟩
    refine ⟨hqP, fun h => hq ?_⟩
    obtain ⟨i, s, hs, hsq⟩ := mem_iUnion.1 h
    have hmem : (s : ℂ) ∈ closedStrip := ⟨by simpa using hs, by simp⟩
    refine mem_iUnion.2 ⟨i, (s : ℂ), ⟨hmem, by simp⟩, hι ?_⟩
    simpa [hG i _ hmem] using hsq
  · rintro q ⟨hqP, hq⟩
    obtain ⟨q', rfl⟩ := hP hqP
    refine ⟨q', ⟨hqP, fun h => hq ?_⟩, rfl⟩
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, w.re, hw.1.1, by simp only [hG i w hw.1, hw.2]⟩

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The strips of an arc basis of the page of angle `π` lie in the page and the binding. -/
theorem strip_mem {d : ℕ} {F : Fin d → ℝ × ℝ → M}
    (hF : IsContactDiagram.IsArcBasis L ({q | π q = -1} \ ⋃ i, range (L i)) F) (i : Fin d)
    {w : ℂ} (hw : w ∈ closedStrip) :
    F i (w.re, w.im) ∈ {q | π q = -1} ∪ ⋃ i, range (L i) := by
  obtain ⟨-, -, hin, ⟨j, φ, -, hj⟩, k, ψ, -, hk⟩ := hF.1 i
  rcases hw.1.1.eq_or_lt with h0 | h0
  · exact Or.inr (mem_iUnion.2 ⟨k, ψ (-w.im), by
      rw [← h0]; simpa using (hk (-w.im) ⟨by linarith [hw.2.2], by linarith [hw.2.1]⟩).symm⟩)
  rcases hw.1.2.eq_or_lt with h1 | h1
  · exact Or.inr (mem_iUnion.2 ⟨j, φ w.im, by rw [h1]; exact (hj _ hw.2).symm⟩)
  exact Or.inl (hin ⟨(w.re, w.im), ⟨⟨h0, h1⟩, hw.2⟩, rfl⟩).1

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The two halves of an open book in the tubes about the binding. -/
theorem tube_mem_halfBook_iff {T : Knot.Tube L}
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) :
    (∀ j t w, T j (t, w) ∈ {q | q ∈ ⋃ i, range (L i) ∨ (π q).im ≤ 0} ↔ w.im ≤ 0) ∧
      ∀ j t w, T j (t, w) ∈ {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (π q).im} ↔ 0 ≤ w.im := by
  have h0 : ∀ j t, T j (t, 0) ∈ ⋃ i, range (L i) := fun j t =>
    mem_iUnion.2 ⟨j, t, (T.core' j t).symm⟩
  have hnotL : ∀ (j : Fin n) t (w : ℂ), w ≠ 0 → T j (t, w) ∉ ⋃ i, range (L i) := by
    intro j t w hw h
    obtain ⟨k, s, hs⟩ := mem_iUnion.1 h
    rw [← T.core' k s] at hs
    exact hw (T.injective hs.symm).2.1
  constructor <;> intro j t w <;> rcases eq_or_ne w 0 with rfl | hw
  · exact iff_of_true (Or.inl (h0 j t)) le_rfl
  · simp only [mem_ofPred_eq, hnotL j t w hw, false_or, hπ j t w hw, Complex.div_ofReal_im,
      div_le_iff₀ (norm_pos_iff.2 hw), zero_mul]
  · exact iff_of_true (Or.inl (h0 j t)) le_rfl
  · simp only [mem_ofPred_eq, hnotL j t w hw, false_or, hπ j t w hw, Complex.div_ofReal_im,
      le_div_iff₀ (norm_pos_iff.2 hw), zero_mul]

/-- A diagram whose bodies are the halves of an open book and whose circles meet the page of angle
`π` in the arcs of a basis and in their pushes, or stay in the middles of the other strips, has this
page without the latter as a page. -/
theorem isPage_of_isArcBasis (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L π)
    (hup : D.upperBody = {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (π q).im})
    (hlow : D.lowerBody = {q | q ∈ ⋃ i, range (L i) ∨ (π q).im ≤ 0})
    {P : Set M} (hP : P = {q | π q = -1} \ ⋃ i, range (L i))
    {F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M} (hF : IsContactDiagram.IsArcBasis L P F)
    {J : Set (Fin (D.genus + 1 - 1))} {r : ℝ} (hr : r < 1)
    (hupper : ∀ i ∈ J, range (D.inclusion ∘ D.upper i) ∩ P = IsContactDiagram.arc (F i) ∩ P)
    (hlower : ∀ i ∈ J, range (D.inclusion ∘ D.lower i) ∩ P = IsContactDiagram.push (F i) ∩ P)
    (hother : ∀ i ∉ J, (range (D.inclusion ∘ D.lower i) ∪ range (D.inclusion ∘ D.upper i)) ∩ P ⊆
      F i '' (Icc 0 1 ×ˢ Icc (-r) r))
    (hz : D.inclusion D.basepoint ∈ P \ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) :
    IsPage (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
        (D.inclusion ⁻¹' (P \ ⋃ i ∈ Jᶜ, F i '' (Icc 0 1 ×ˢ Icc (-r) r)))
        (fun i => stripMap D.inclusion (F i)) ∧
      ∀ i, ∀ w ∈ closedStrip, D.inclusion (stripMap D.inclusion (F i) w) = F i (w.re, w.im) := by
  obtain ⟨hsm, -, T, hT, hπ⟩ := hB
  obtain ⟨hstrip, hdisj, ⟨e⟩⟩ := hF
  have hS := D.isDiagram.complexStructure
  set ι := D.inclusion
  have hinj := hS.isEmbedding.injective
  set R := ⋃ i ∈ Jᶜ, F i '' (Icc (0 : ℝ) 1 ×ˢ Icc (-r) r) with hR
  -- the halves of the book in the tubes
  obtain ⟨hT₁, hT₂⟩ := tube_mem_halfBook_iff hπ
  rw [← hlow] at hT₁
  rw [← hup] at hT₂
  -- the page and the binding lie on the surface
  have hrange : ∀ q, q ∈ ⋃ i, range (L i) ∨ q ∈ P → q ∈ range ι := by
    rintro q (hq | hq) <;> rw [hS.range_eq, hlow, hup]
    · exact ⟨Or.inl hq, Or.inl hq⟩
    · have hq' : π q = -1 := (hP ▸ hq).1
      exact ⟨Or.inr (by simp [hq']), Or.inr (by simp [hq'])⟩
  have hopenP : ∀ i, ∀ w ∈ closedStrip, w.re ∈ Ioo (0 : ℝ) 1 → F i (w.re, w.im) ∈ P :=
    fun i w hw hre => (hstrip i).2.2.1 (mem_image_of_mem _
      (show (w.re, w.im) ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 from ⟨hre, hw.2⟩))
  have hendL : ∀ i, ∀ w ∈ closedStrip, w.re ∉ Ioo (0 : ℝ) 1 →
      F i (w.re, w.im) ∈ ⋃ j, range (L j) := by
    intro i w hw hre
    obtain ⟨-, -, -, ⟨j, φ, -, hj⟩, k, ψ, -, hk⟩ := hstrip i
    rcases lt_or_eq_of_le hw.1.2 with h1 | h1
    · rcases lt_or_eq_of_le hw.1.1 with h0 | h0
      · exact absurd ⟨h0, h1⟩ hre
      · rw [← h0]
        exact mem_iUnion.2 ⟨k, ψ (-w.im),
          by simpa using (hk (-w.im) ⟨by linarith [hw.2.2], by linarith [hw.2.1]⟩).symm⟩
    · rw [h1]
      exact mem_iUnion.2 ⟨j, φ w.im, (hj _ hw.2).symm⟩
  have hmaps : ∀ i, MapsTo (F i) (Icc 0 1 ×ˢ Icc (-1) 1) (range ι) := by
    rintro i ⟨s, u⟩ hsu
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · exact hrange _ (Or.inr (hopenP i ⟨s, u⟩ ⟨hsu.1, hsu.2⟩ hs))
    · exact hrange _ (Or.inl (hendL i ⟨s, u⟩ ⟨hsu.1, hsu.2⟩ hs))
  have hι : ∀ i, ∀ w ∈ closedStrip, ι (stripMap ι (F i) w) = F i (w.re, w.im) :=
    fun i w hw => comp_stripMap (hmaps i) hw
  have hbox : Icc (0 : ℝ) 1 ×ˢ Icc (-r) r ⊆ Icc 0 1 ×ˢ Icc (-1) 1 :=
    prod_mono_right (Icc_subset_Icc (by linarith) hr.le)
  have hc : ∀ i, ContinuousOn (stripMap ι (F i)) closedStrip := fun i =>
    continuousOn_stripMap hS.isEmbedding (hmaps i) (hstrip i).1
  have hi : ∀ i, InjOn (stripMap ι (F i)) closedStrip := fun i =>
    injOn_stripMap (hmaps i) (hstrip i).2.1
  have hdis : ∀ ⦃i j⦄, i ≠ j → Disjoint (stripMap ι (F i) '' closedStrip)
      (stripMap ι (F j) '' closedStrip) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', h⟩
    have h' := congrArg ι h
    rw [hι j w' hw', hι i w hw] at h'
    exact Set.disjoint_left.1 (hdisj hij) ⟨(w.re, w.im), ⟨hw.1, hw.2⟩, rfl⟩
      ⟨(w'.re, w'.im), ⟨hw'.1, hw'.2⟩, h'⟩
  -- the other strips are off the page
  have hRi : ∀ i ∈ J, ∀ w ∈ closedStrip, F i (w.re, w.im) ∉ R := by
    intro i hi w hw h
    obtain ⟨j, hj, p, hp, he⟩ := mem_iUnion₂.1 h
    refine Set.disjoint_left.1 (hdisj (i := j) (j := i) fun h => hj (by rwa [h]))
      (mem_image_of_mem _ (hbox hp)) ?_
    rw [he]
    exact ⟨(w.re, w.im), ⟨hw.1, hw.2⟩, rfl⟩
  have hRc : IsClosed R := (toFinite Jᶜ).isClosed_biUnion fun i _ =>
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ((hstrip i).1.mono hbox)).isClosed
  -- a part of the surface that meets the page as a set of points of strips
  have hpart : ∀ i (c : Circle → D.Surface) (g : ℝ → ℝ),
      (∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Icc (-1 : ℝ) 1) →
      range (ι ∘ c) ∩ P = (fun s => F i (s, g s)) '' Icc 0 1 ∩ P →
      range c ∩ ι ⁻¹' (P \ R) =
        stripMap ι (F i) '' {w ∈ closedStrip | w.im = g w.re} ∩ ι ⁻¹' (P \ R) := by
    intro i c g hg hc
    ext q
    refine and_congr_left fun hq => ⟨?_, ?_⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨⟨s, hs, hsq⟩, -⟩ := hc.subset ⟨⟨u, rfl⟩, hq.1⟩
      have hw : (⟨s, g s⟩ : ℂ) ∈ closedStrip := ⟨hs, hg s hs⟩
      exact ⟨_, ⟨hw, rfl⟩, hinj ((hι i _ hw).trans hsq)⟩
    · rintro ⟨w, ⟨hw, hwg⟩, rfl⟩
      obtain ⟨⟨u, hu⟩, -⟩ := hc.symm.subset
        ⟨⟨w.re, hw.1, by simpa only [← hwg] using (hι i w hw).symm⟩, hq.1⟩
      exact ⟨u, hinj hu⟩
  -- the page is open in the surface, on which the angle is `0` or `π` off the binding
  have hPo : IsOpen (ι ⁻¹' P) := by
    have hBc : IsClosed (⋃ i, range (L i)) :=
      isClosed_iUnion_of_finite fun i => (L.isCompact_range i).isClosed
    have hcont : ContinuousOn (π ∘ ι) (ι ⁻¹' (⋃ i, range (L i))ᶜ) := fun q hq =>
      ((hsm _ hq).1.continuousAt.comp hS.isEmbedding.continuous.continuousAt).continuousWithinAt
    have hopen := hcont.isOpen_inter_preimage (hBc.isOpen_compl.preimage hS.isEmbedding.continuous)
      (isOpen_lt Complex.continuous_re continuous_const : IsOpen {w : ℂ | w.re < 0})
    convert hopen using 1
    ext q
    rw [mem_preimage, hP]
    refine ⟨fun h => ⟨h.2, ?_⟩, fun ⟨hq, hre⟩ => ⟨?_, hq⟩⟩
    · simp [show π (ι q) = -1 from h.1]
    · have hmem := hS.range_eq.subset (mem_range_self q)
      rw [hlow, hup] at hmem
      have h0 : (π (ι q)).im = 0 := le_antisymm (hmem.1.resolve_left hq) (hmem.2.resolve_left hq)
      have h1 := (Complex.sq_norm (π (ι q))).symm.trans (by rw [(hsm _ hq).2.1, one_pow])
      rw [Complex.normSq_apply, h0, mul_zero, add_zero, mul_self_eq_one_iff] at h1
      exact Complex.ext ((h1.resolve_left fun h => by
        have : (π (ι q)).re < 0 := hre
        linarith).trans (by simp)) (h0.trans (by simp))
  have hmem : ∀ i, ∀ w ∈ closedStrip, stripMap ι (F i) w ∈ ι ⁻¹' P ↔ w.re ∈ Ioo (0 : ℝ) 1 := by
    intro i w hw
    rw [mem_preimage, hι i w hw]
    exact ⟨fun h => by_contra fun hre => (hP ▸ h).2 (hendL i w hw hre), hopenP i w hw⟩
  have hconn : IsPreconnected (ι ⁻¹' (P \ R) \ ⋃ i ∈ J, stripMap ι (F i) '' midLine) := by
    classical
    have h1 : IsPreconnected (ι ⁻¹' P \ ⋃ i, stripMap ι (F i) '' midLine) := by
      rw [← hS.isEmbedding.isInducing.isPreconnected_image,
        image_sdiff_midLine hinj (fun q hq => hrange q (Or.inr hq)) hι,
        isPreconnected_iff_preconnectedSpace]
      have : PreconnectedSpace (ball (0 : ℂ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_ball _ _).isPreconnected
      exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
    let u : Fin (D.genus + 1 - 1) → ℝ := fun i => if i ∈ J then 0 else r
    have hu : ∀ i, u i < 1 := fun i => by
      simp only [u]
      split_ifs <;> linarith
    have h := isPreconnected_sdiff_strips hc hi hdis (fun i => isOpen_image_plane isOpen_openStrip
      ((hc i).mono openStrip_subset_closedStrip) ((hi i).mono openStrip_subset_closedStrip))
      hmem h1 (c := fun i => {w ∈ closedStrip | |w.im| ≤ u i})
      (fun i w hw => hw.1) (fun i w hw hre => ⟨hre, abs_lt.1 (hw.2.trans_lt (hu i))⟩)
      fun i w hw hwc => ?_
    · rw [preimage_sdiff, sdiff_sdiff]
      convert h using 2
      ext x
      constructor
      · rintro (hx | hx)
        · obtain ⟨i, hi, p, hp, he⟩ := mem_iUnion₂.1 hx
          have hp' : (⟨p.1, p.2⟩ : ℂ) ∈ closedStrip := ⟨(hbox hp).1, (hbox hp).2⟩
          refine mem_iUnion.2 ⟨i, ⟨p.1, p.2⟩, ⟨hp', ?_⟩, hinj ((hι i _ hp').trans he)⟩
          simpa only [u, if_neg hi] using abs_le.2 hp.2
        · obtain ⟨i, hi, w, hw, rfl⟩ := mem_iUnion₂.1 hx
          exact mem_iUnion.2 ⟨i, w, ⟨hw.1, by simp [u, hi, hw.2]⟩, rfl⟩
      · intro hx
        obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hx
        by_cases hi : i ∈ J
        · exact Or.inr (mem_iUnion₂.2 ⟨i, hi, w, ⟨hw.1, by simpa [u, hi] using hw.2⟩, rfl⟩)
        · refine Or.inl (mem_iUnion₂.2 ⟨i, hi, (w.re, w.im), ⟨hw.1.1, abs_le.1 ?_⟩,
            (hι i w hw.1).symm⟩)
          simpa only [u, if_neg hi] using hw.2
    · have h2 : u i < |w.im| := not_le.1 fun h => hwc ⟨openStrip_subset_closedStrip hw, h⟩
      rcases lt_abs.1 h2 with h3 | h3
      · exact Or.inl fun t ht h4 => (h3.trans_le ht.1).not_ge ((le_abs_self t).trans h4.2)
      · exact Or.inr fun t ht h4 =>
          (h3.trans_le (neg_le_neg ht.2)).not_ge ((neg_le_abs t).trans h4.2)
  have hzR : ι D.basepoint ∉ R := fun h => by
    obtain ⟨j, -, p, hp, he⟩ := mem_iUnion₂.1 h
    exact hz.2 (mem_iUnion.2 ⟨j, p, hbox hp, he⟩)
  refine ⟨⟨hPo.sdiff (hRc.preimage hS.isEmbedding.continuous), fun i _ => hc i, fun i _ => hi i,
    fun i _ j _ hij => hdis hij, fun i hi w hw => ?_, fun i _ => ?_, hconn,
    fun i hi => hpart i (D.lower i) (fun s => 2 * s - 1)
      (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) (hlower i hi),
    fun i hi => hpart i (D.upper i) (fun _ => 0) (fun _ _ => by norm_num) (hupper i hi),
    fun i hi => Set.disjoint_left.2 fun x hx hxP => hxP.2 (mem_iUnion₂.2 ⟨i, hi, hother i hi
      ⟨?_, hxP.1⟩⟩), ⟨hz.1, hzR⟩, ?_⟩, hι⟩
  · rw [← hmem i w hw]
    refine and_iff_left ?_
    rw [hι i w hw]
    exact hRi i hi w hw
  · obtain ⟨hc, hi, hPi, ⟨j, φ, hφ, hj⟩, -⟩ := hstrip i
    exact hasLocalDegree_stripMap hT hS hπ hT₁ hT₂ (hmaps i) hc hi (hP ▸ hPi) hφ hj
  · rw [range_comp, range_comp, ← image_union]
    exact mem_image_of_mem ι hx
  · rintro i - ⟨w, hw, hwz⟩
    exact hz.2 (mem_iUnion.2 ⟨i, (w.re, w.im), ⟨hw.1, hw.2⟩,
      (hι i w hw).symm.trans (congrArg ι hwz)⟩)

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- A page turn carries the curves of the page of angle `π` off this page. -/
theorem union_inter_page {H : ℝ → M ≃ₜ M} (hH : IsContactDiagram.IsPageTurn L π H) {C : Set M}
    (hC : C ⊆ {q | π q = -1} ∪ ⋃ i, range (L i)) :
    (C ∪ H Real.pi ⁻¹' C) ∩ ({q | π q = -1} \ ⋃ i, range (L i)) =
        C ∩ ({q | π q = -1} \ ⋃ i, range (L i)) ∧
      (C ∪ H Real.pi '' C) ∩ ({q | π q = -1} \ ⋃ i, range (L i)) =
        C ∩ ({q | π q = -1} \ ⋃ i, range (L i)) := by
  obtain ⟨-, -, hfix, hturn⟩ := hH
  have key : ∀ q ∉ ⋃ i, range (L i), π q = -1 →
      H Real.pi q ∉ {q | π q = -1} ∪ ⋃ i, range (L i) := by
    rintro q hq hq1 (h | h)
    · have h' := hturn Real.pi q hq
      rw [show π (H Real.pi q) = -1 from h, hq1, Circle.coe_exp, Complex.exp_pi_mul_I] at h'
      norm_num at h'
    · exact hq ((H Real.pi).injective (hfix Real.pi _ h) ▸ h)
  constructor
  · refine Subset.antisymm ?_ (inter_subset_inter_left _ subset_union_left)
    rintro q ⟨hq | hq, hqP⟩
    · exact ⟨hq, hqP⟩
    · exact absurd (hC hq) (key q hqP.2 hqP.1)
  · refine Subset.antisymm ?_ (inter_subset_inter_left _ subset_union_left)
    rintro q ⟨hq | ⟨q', hq', rfl⟩, hqP⟩
    · exact ⟨hq, hqP⟩
    · by_cases hL : q' ∈ ⋃ i, range (L i)
      · exact absurd ((hfix Real.pi q' hL).symm ▸ hL) hqP.2
      · exact absurd (Or.inl hqP.1) (key q' hL ((hC hq').resolve_right hL))

/-- The page of a diagram of an open book whose circles lie over graphs in the strips of a basis.
Some of the circles lie over the middle lines and the diagonals; the others are taken out. -/
theorem isPage_of_graphs (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L π)
    (hup : D.upperBody = {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (π q).im})
    (hlow : D.lowerBody = {q | q ∈ ⋃ i, range (L i) ∨ (π q).im ≤ 0})
    {H : ℝ → M ≃ₜ M} (hH : IsContactDiagram.IsPageTurn L π H)
    {F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M}
    (hF : IsContactDiagram.IsArcBasis L ({q | π q = -1} \ ⋃ i, range (L i)) F)
    {J : Set (Fin (D.genus + 1 - 1))} {r : ℝ} (hr : r < 1) {a b : Fin (D.genus + 1 - 1) → ℝ → ℝ}
    (ha : ∀ i ∈ J, ∀ s, a i s = 2 * s - 1) (hb : ∀ i ∈ J, ∀ s, b i s = 0)
    (har : ∀ i ∉ J, ∀ s, |a i s| ≤ r) (hbr : ∀ i ∉ J, ∀ s, |b i s| ≤ r)
    (hupper : ∀ i, range (D.inclusion ∘ D.upper i) = (fun s => F i (s, b i s)) '' Icc 0 1 ∪
      H Real.pi ⁻¹' ((fun s => F i (s, b i s)) '' Icc 0 1))
    (hlower : ∀ i, range (D.inclusion ∘ D.lower i) = (fun s => F i (s, a i s)) '' Icc 0 1 ∪
      H Real.pi '' ((fun s => F i (s, a i s)) '' Icc 0 1))
    (hz : D.inclusion D.basepoint ∈
      ({q | π q = -1} \ ⋃ i, range (L i)) \ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) :
    IsPage (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
        (D.inclusion ⁻¹' (({q | π q = -1} \ ⋃ i, range (L i)) \
          ⋃ i ∈ Jᶜ, F i '' (Icc 0 1 ×ˢ Icc (-r) r)))
        (fun i => stripMap D.inclusion (F i)) ∧
      ∀ i, ∀ w ∈ closedStrip, D.inclusion (stripMap D.inclusion (F i) w) = F i (w.re, w.im) := by
  have har' : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, a i s ∈ Icc (-1 : ℝ) 1 := fun i s hs => by
    by_cases hi : i ∈ J
    · rw [ha i hi]
      constructor <;> linarith [hs.1, hs.2]
    · exact abs_le.1 ((har i hi s).trans hr.le)
  have hbr' : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, b i s ∈ Icc (-1 : ℝ) 1 := fun i s _ => by
    by_cases hi : i ∈ J
    · rw [hb i hi]
      norm_num
    · exact abs_le.1 ((hbr i hi s).trans hr.le)
  have hgr : ∀ {g : Fin (D.genus + 1 - 1) → ℝ → ℝ},
      (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, g i s ∈ Icc (-1 : ℝ) 1) →
      ∀ i, (fun s => F i (s, g i s)) '' Icc 0 1 ⊆ {q | π q = -1} ∪ ⋃ i, range (L i) := by
    rintro g hg i _ ⟨s, hs, rfl⟩
    exact strip_mem hF i (w := ⟨s, g i s⟩) ⟨hs, hg i s hs⟩
  refine isPage_of_isArcBasis hB hup hlow rfl hF hr (fun i hi => ?_) (fun i hi => ?_)
    (fun i hi => ?_) hz
  · rw [hupper i, (union_inter_page hH (hgr hbr' i)).1]
    simp only [hb i hi]
    rfl
  · rw [hlower i, (union_inter_page hH (hgr har' i)).2]
    simp only [ha i hi]
    rfl
  · rw [union_inter_distrib_right, hlower i, hupper i, (union_inter_page hH (hgr har' i)).2,
      (union_inter_page hH (hgr hbr' i)).1]
    rintro _ (⟨⟨s, hs, rfl⟩, -⟩ | ⟨⟨s, hs, rfl⟩, -⟩)
    · exact ⟨_, ⟨hs, abs_le.1 (har i hi s)⟩, rfl⟩
    · exact ⟨_, ⟨hs, abs_le.1 (hbr i hi s)⟩, rfl⟩

/-- The page of a contact diagram, from its data. -/
theorem isPage_of_isPageTurn (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L π)
    (hup : D.upperBody = {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (π q).im})
    (hlow : D.lowerBody = {q | q ∈ ⋃ i, range (L i) ∨ (π q).im ≤ 0})
    {H : ℝ → M ≃ₜ M} (hH : IsContactDiagram.IsPageTurn L π H)
    {F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M}
    (hF : IsContactDiagram.IsArcBasis L ({q | π q = -1} \ ⋃ i, range (L i)) F)
    (hupper : ∀ i, range (D.inclusion ∘ D.upper i) =
      IsContactDiagram.arc (F i) ∪ H Real.pi ⁻¹' IsContactDiagram.arc (F i))
    (hlower : ∀ i, range (D.inclusion ∘ D.lower i) =
      IsContactDiagram.push (F i) ∪ H Real.pi '' IsContactDiagram.push (F i))
    (hz : D.inclusion D.basepoint ∈
      ({q | π q = -1} \ ⋃ i, range (L i)) \ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) :
    IsPage (range ∘ D.lower) (range ∘ D.upper) D.basepoint univ
        (D.inclusion ⁻¹' ({q | π q = -1} \ ⋃ i, range (L i)))
        (fun i => stripMap D.inclusion (F i)) ∧
      ∀ i, ∀ w ∈ closedStrip, D.inclusion (stripMap D.inclusion (F i) w) = F i (w.re, w.im) := by
  simpa using isPage_of_graphs hB hup hlow hH hF (J := univ) zero_lt_one (a := fun _ s => 2 * s - 1)
    (b := fun _ _ => 0) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun i hi => absurd (mem_univ i) hi)
    (fun i hi => absurd (mem_univ i) hi) hupper hlower hz

/-- **The page of a contact diagram.**  The page of angle `π` of the open book of a contact diagram
is a page, and the distinguished generator consists of the middles of its strips. -/
theorem exists_isPage {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {x : D.Generator}
    (hx : IsContactDiagram o α D x) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) M n) (π : M → ℂ)
      (F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M),
      Manifold3.IsSupportingOpenBook o α L π ∧
      D.upperBody = {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (π q).im} ∧
      D.lowerBody = {q | q ∈ ⋃ i, range (L i) ∨ (π q).im ≤ 0} ∧
      IsContactDiagram.IsArcBasis L ({q | π q = -1} \ ⋃ i, range (L i)) F ∧
      IsPage (range ∘ D.lower) (range ∘ D.upper) D.basepoint univ
        (D.inclusion ⁻¹' ({q | π q = -1} \ ⋃ i, range (L i)))
        (fun i => stripMap D.inclusion (F i)) ∧
      (∀ i, ∀ w ∈ closedStrip, D.inclusion (stripMap D.inclusion (F i) w) = F i (w.re, w.im)) ∧
      SymmetricProductSpace.mk (fun i => stripMap D.inclusion (F i) (1 / 2)) = x.1 := by
  obtain ⟨n, L, π, hb, hup, hlow, H, F, p, hH, hF, hupper, hlower, hz, hp, hpx⟩ := hx
  obtain ⟨hpage, hι⟩ := isPage_of_isPageTurn hb.2.1 hup hlow hH hF hupper hlower hz
  refine ⟨n, L, π, F, hb, hup, hlow, hF, hpage, hι, ?_⟩
  rw [← hpx]
  refine congrArg _ (funext fun i => D.isDiagram.complexStructure.isEmbedding.injective ?_)
  rw [hι i _ (by norm_num [closedStrip]), hp i]
  norm_num

end FurtherProofs.ContactClass
