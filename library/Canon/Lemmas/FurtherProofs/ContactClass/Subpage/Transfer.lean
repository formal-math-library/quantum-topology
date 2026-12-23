/-
Pages are carried to diagrams that agree with the given one near the page.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.PageIn
import Canon.Lemmas.Surface.PlaneChartsDomain

/-!
# Diagrams that agree near a page

When an open part of the surface of a diagram with a page is mapped to the surface of another
diagram, over the manifold and keeping the orientation, and the circles of the two diagrams that
meet the page are the same, then the piece is a page of the other diagram as well.

## Main results

* `FurtherProofs.ContactClass.hasLocalDegree_comp`: the local degree of a composite.
* `FurtherProofs.ContactClass.HasPage.transfer`: the page of the other diagram.
-/

open Set Filter Function Topology FloerAnalysis FloerAnalysis.Contact HeegaardFloer
open HeegaardFloer.ModelDisk
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

section Degree

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S']

/-- A map which preserves the orientation at a point does not change the local degree there. -/
theorem hasLocalDegree_comp {e : S → S'} {F : ℂ → S} {a : ℂ} {n : ℤ} (hF : HasLocalDegree F a n)
    (hc : ∀ᶠ z in 𝓝 a, ContinuousAt F z) (he : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (F a))
    (hec : ∀ᶠ x in 𝓝 (F a), ContinuousAt e x)
    (hdet : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (F a) : ℂ →L[ℝ] ℂ).det) :
    HasLocalDegree (e ∘ F) a n := by
  set ψ := chartAt ℂ (F a)
  have hsrc : F a ∈ ψ.source := mem_chart_source ℂ _
  have hd : HasFDerivAt (fun w => chartAt ℂ (e (F a)) (e (ψ.symm w)))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (F a) : ℂ →L[ℝ] ℂ) (ψ (F a)) := by
    have h := he.hasMFDerivAt.2
    simp only [writtenInExtChartAt, mfld_simps] at h
    exact hasFDerivWithinAt_univ.1 h
  refine hasLocalDegree_of_eq_comp (γ := fun w => e (ψ.symm (w + ψ (F a))))
    (h := fun z => ψ (F z) - ψ (F a)) (L := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (F a)) ?_ hdet
    (sub_self _) ?_ hF
  · have h1 : HasFDerivAt (fun w : ℂ => w + ψ (F a)) (ContinuousLinearMap.id ℝ ℂ) 0 :=
      (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).add_const _
    have h2 : HasFDerivAt (fun w => chartAt ℂ (e (F a)) (e (ψ.symm w)))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (F a) : ℂ →L[ℝ] ℂ) (0 + ψ (F a)) := by rwa [zero_add]
    exact h2.comp (0 : ℂ) h1
  · filter_upwards [hc, hc.self_of_nhds.eventually hec,
      hc.self_of_nhds.eventually_mem (ψ.open_source.mem_nhds hsrc)] with z hz hze hzs
    refine ⟨hze.comp hz, ((ψ.continuousAt hzs).comp hz).sub continuousAt_const, ?_⟩
    rw [sub_add_cancel, ψ.left_inv hzs]
    rfl

end Degree

section Traces

variable {M : Type} {Q : Set M}

/-- On `Q` the circles `c'` have the traces of the circles `c`; the others miss `Q`. -/
def HasTracesOf (Q : Set M) {n n' : ℕ} (c : Fin n → Circle → M) (c' : Fin n' → Circle → M) :
    Prop :=
  (∀ i, ∃ i', range (c' i') ∩ Q = range (c i) ∩ Q) ∧
    ∀ i', (∃ i, range (c' i') ∩ Q = range (c i) ∩ Q) ∨ Disjoint (range (c' i')) Q

/-- Traces on a set determine those on its subsets. -/
theorem HasTracesOf.mono {K : Set M} {n n' : ℕ} {c : Fin n → Circle → M}
    {c' : Fin n' → Circle → M} (h : HasTracesOf K c c') (hQK : Q ⊆ K) : HasTracesOf Q c c' := by
  have e : ∀ {A B : Set M}, A ∩ K = B ∩ K → A ∩ Q = B ∩ Q := fun {A B} hAB => by
    rw [← inter_eq_self_of_subset_right hQK, ← inter_assoc, hAB, inter_assoc]
  exact ⟨fun i => (h.1 i).imp fun _ => e, fun i' => (h.2 i').imp (Exists.imp fun _ => e)
    fun h' => h'.mono_right hQK⟩

/-- Whether a part of a surface comes to the edge of `Q` from inside only is seen in the
manifold. -/
theorem inter_closure_preimage_subset_iff {S M : Type*} [TopologicalSpace S] [TopologicalSpace M]
    {e : S → M} (he : IsEmbedding e) {Q : Set M} (hQ : Q ⊆ range e) (c : Set S) :
    c ∩ closure (e ⁻¹' Q) ⊆ closure (c ∩ e ⁻¹' Q) ↔
      e '' c ∩ closure Q ⊆ closure (e '' c ∩ Q) := by
  rw [he.isInducing.closure_eq_preimage_closure_image,
    he.isInducing.closure_eq_preimage_closure_image, image_preimage_eq_of_subset hQ,
    image_inter_preimage]
  constructor
  · rintro h _ ⟨⟨x, hx, rfl⟩, hxQ⟩
    exact h ⟨hx, hxQ⟩
  · exact fun h x hx => h ⟨mem_image_of_mem e hx.1, hx.2⟩

/-- Circles with the traces of others come to the edge of `Q` from inside only if those do. -/
theorem HasTracesOf.inter_closure_subset [TopologicalSpace M] {S S' : Type*} [TopologicalSpace S]
    [TopologicalSpace S'] {e : S → M} {e' : S' → M} (he : IsEmbedding e) (he' : IsEmbedding e')
    (hQ : Q ⊆ range e) (hQ' : Q ⊆ range e') {n n' : ℕ} {c : Fin n → Circle → S} {c' : Fin n' → Circle → S'}
    (h : HasTracesOf (closure Q) (fun i => e ∘ c i) fun i => e' ∘ c' i)
    (hc : ∀ i, range (c i) ∩ closure (e ⁻¹' Q) ⊆ closure (range (c i) ∩ e ⁻¹' Q)) (i' : Fin n') :
    range (c' i') ∩ closure (e' ⁻¹' Q) ⊆ closure (range (c' i') ∩ e' ⁻¹' Q) := by
  rw [inter_closure_preimage_subset_iff he' hQ', ← range_comp]
  obtain ⟨i, hi⟩ | hd := h.2 i'
  · have hi' : range (e' ∘ c' i') ∩ Q = range (e ∘ c i) ∩ Q := by
      rw [← inter_eq_self_of_subset_right (subset_closure (s := Q)), ← inter_assoc, hi, inter_assoc]
    rw [hi, hi', range_comp]
    exact (inter_closure_preimage_subset_iff he hQ _).1 (hc i)
  · rw [hd.inter_eq]
    exact empty_subset _

end Traces

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {κ : Type*} {D D' : AnalyticDiagram o} {Q : Set M}
  {G : κ → ℂ → M}

/-- **The page is carried along.** -/
theorem HasPage.transfer (h : HasPage D Q G) {e : D.Surface → D'.Surface} {W : Set D.Surface}
    (hW : IsOpen W) (he : MDifferentiableOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e W)
    (hor : IsOrientationPreservingOn e W) (heι : ∀ x ∈ W, D'.inclusion (e x) = D.inclusion x)
    (hQW : D.inclusion ⁻¹' Q ⊆ W) (hGW : ∀ k, ∀ w ∈ closedStrip, ∀ x, D.inclusion x = G k w → x ∈ W)
    (hlow : HasTracesOf (closure Q) (fun i => D.inclusion ∘ D.lower i)
      fun i => D'.inclusion ∘ D'.lower i)
    (hupp : HasTracesOf (closure Q) (fun i => D.inclusion ∘ D.upper i)
      fun i => D'.inclusion ∘ D'.upper i)
    (hz : D'.inclusion D'.basepoint = D.inclusion D.basepoint) : HasPage D' Q G := by
  classical
  obtain ⟨a, b, j, F, ha, hb, hj, hF, hP⟩ := h.exists_isPage
  have hi : Injective D.inclusion := D.isDiagram.complexStructure.isEmbedding.injective
  have hi' : Injective D'.inclusion := D'.isDiagram.complexStructure.isEmbedding.injective
  have hinj : InjOn e W := fun x hx y hy hxy => hi (by rw [← heι x hx, ← heι y hy, hxy])
  have hhalf : (1 / 2 : ℂ) ∈ closedStrip := by norm_num [closedStrip]
  have hFW : ∀ k, MapsTo (F (j k)) closedStrip W := fun k w hw => hGW k w hw _ (hF k w hw)
  have hQ : D'.inclusion ⁻¹' Q = e '' (D.inclusion ⁻¹' Q) := by
    refine Subset.antisymm (fun y hy => ?_) ?_
    · obtain ⟨x, hx⟩ := h.subset_range hy
      have hxQ : x ∈ D.inclusion ⁻¹' Q := by rwa [mem_preimage, hx]
      exact ⟨x, hxQ, hi' ((heι x (hQW hxQ)).trans hx)⟩
    · rintro _ ⟨x, hx, rfl⟩
      rwa [mem_preimage, heι x (hQW hx)]
  -- the circles of the other diagram that cross the page
  have key : ∀ {c : Fin (D.genus + 1 - 1) → Circle → D.Surface}
      {c' : Fin (D'.genus + 1 - 1) → Circle → D'.Surface}
      {s : Fin (D.genus + 1 - 1) → Set D.Surface} {L : Set ℂ}, range s = range (range ∘ c) →
      HasTracesOf Q (fun i => D.inclusion ∘ c i) (fun i => D'.inclusion ∘ c' i) →
      Pairwise (fun i i' => Disjoint (range (D'.inclusion ∘ c' i)) (range (D'.inclusion ∘ c' i'))) →
      (1 / 2 ∈ L) → L ⊆ closedStrip →
      (∀ i ∈ range j, s i ∩ D.inclusion ⁻¹' Q = F i '' L ∩ D.inclusion ⁻¹' Q) →
      (∀ i ∉ range j, Disjoint (s i) (D.inclusion ⁻¹' Q)) →
      ∃ l : κ → Fin (D'.genus + 1 - 1), Injective l ∧
        (∀ k, range (c' (l k)) ∩ e '' (D.inclusion ⁻¹' Q) =
          (e ∘ F (j k)) '' L ∩ e '' (D.inclusion ⁻¹' Q)) ∧
        ∀ i ∉ range l, Disjoint (range (c' i)) (e '' (D.inclusion ⁻¹' Q)) := by
    intro c c' s L hs hcc hdis hL hLs hsj hso
    have hc'inj : ∀ i i', ∀ x ∈ range (D'.inclusion ∘ c' i), x ∈ range (D'.inclusion ∘ c' i') →
        i = i' := fun i i' x hx hx' => by
      by_contra hn
      exact disjoint_left.1 (hdis hn) hx hx'
    choose l hl using fun k => show ∃ i', range (D'.inclusion ∘ c' i') ∩ Q =
        D.inclusion '' s (j k) ∩ Q by
      obtain ⟨i, hi⟩ := hs.le (mem_range_self (j k))
      obtain ⟨i', hi'⟩ := hcc.1 i
      exact ⟨i', by rw [hi', range_comp, ← hi]; rfl⟩
    have hmem : ∀ k, ∀ x ∈ D.inclusion ⁻¹' Q, e x ∈ range (c' (l k)) ↔ x ∈ s (j k) :=
      fun k x hx => by
        have h1 : D.inclusion x ∈ range (D'.inclusion ∘ c' (l k)) ↔ D.inclusion x ∈
            D.inclusion '' s (j k) := by
          simpa only [mem_inter_iff, mem_preimage.1 hx, and_true] using
            Set.ext_iff.1 (hl k) (D.inclusion x)
        rw [← hi'.mem_set_image, ← range_comp, heι x (hQW hx), h1, hi.mem_set_image]
    have hmid : ∀ k, F (j k) (1 / 2) ∈ s (j k) ∩ D.inclusion ⁻¹' Q := fun k => by
      rw [hsj _ (mem_range_self k)]
      exact ⟨mem_image_of_mem _ hL, (hP.mem_iff _ (mem_range_self k) _ hhalf).2 (by norm_num)⟩
    refine ⟨l, fun k k' hkk => ?_, fun k => ?_, fun i hil => ?_⟩
    · by_contra hn
      have h2 := hmid k
      have h3 : F (j k) (1 / 2) ∈ s (j k') ∩ D.inclusion ⁻¹' Q :=
        ⟨(hmem k' _ h2.2).1 (hkk ▸ (hmem k _ h2.2).2 h2.1), h2.2⟩
      rw [hsj _ (mem_range_self k')] at h3
      obtain ⟨⟨w, hw, hwe⟩, -⟩ := h3
      exact disjoint_left.1 (hP.disjoint (mem_range_self k) (mem_range_self k') fun h' =>
        hn (hj h')) ⟨_, hhalf, rfl⟩ ⟨w, hLs hw, hwe⟩
    · ext y
      refine and_congr_left fun hy => ?_
      obtain ⟨x, hx, rfl⟩ := hy
      have h1 : x ∈ s (j k) ↔ x ∈ F (j k) '' L := by
        have := Set.ext_iff.1 (hsj _ (mem_range_self k)) x
        simpa only [mem_inter_iff, hx, and_true] using this
      rw [hmem k x hx, h1, image_comp]
      exact (hinj.mem_image_iff ((image_mono hLs).trans (hFW k).image_subset) (hQW hx)).symm
    · refine disjoint_left.2 ?_
      rintro _ hy ⟨x, hx, rfl⟩
      have hy' : D.inclusion x ∈ range (D'.inclusion ∘ c' i) := by
        rw [range_comp, ← heι x (hQW hx)]
        exact mem_image_of_mem _ hy
      obtain ⟨i₀, hi₀⟩ | hd := hcc.2 i
      · obtain ⟨k₀, hk₀⟩ := hs.ge (mem_range_self i₀)
        have h1 : range (D'.inclusion ∘ c' i) ∩ Q = D.inclusion '' s k₀ ∩ Q := by
          rw [hi₀, range_comp, hk₀]
          rfl
        by_cases hk : k₀ ∈ range j
        · obtain ⟨k, rfl⟩ := hk
          have h2 : D.inclusion x ∈ range (D'.inclusion ∘ c' (l k)) ∩ Q := by
            rw [hl, ← h1]
            exact ⟨hy', hx⟩
          exact hil ⟨k, hc'inj _ _ _ h2.1 hy'⟩
        · have h2 : D.inclusion x ∈ D.inclusion '' s k₀ ∩ Q := h1 ▸ ⟨hy', hx⟩
          exact disjoint_left.1 (hso k₀ hk) (hi.mem_set_image.1 h2.1) hx
      · exact disjoint_left.1 hd hy' hx
  have hdia := D'.isDiagram.isPointed
  obtain ⟨l, hlinj, hl, hlo⟩ := key (L := {w ∈ closedStrip | w.im = 2 * w.re - 1}) ha
    (hlow.mono subset_closure)
    hdia.lower_disjoint ⟨hhalf, by norm_num⟩ (fun w hw => hw.1) hP.lower
    fun i hi => (hP.other i hi).mono_left subset_union_left
  obtain ⟨u, huinj, hu, huo⟩ := key (L := midLine) hb
    (hupp.mono subset_closure) hdia.upper_disjoint
    ⟨hhalf, by norm_num⟩ (fun w hw => hw.1) hP.upper
    fun i hi => (hP.other i hi).mono_left subset_union_right
  let σ : Equiv.Perm (Fin (D'.genus + 1 - 1)) := Equiv.extendSubtype
    (p := (· ∈ range l)) (q := (· ∈ range u))
    ((Equiv.ofInjective l hlinj).symm.trans (Equiv.ofInjective u huinj))
  have hσ : ∀ k, σ (l k) = u k := fun k => by
    refine (Equiv.extendSubtype_apply_of_mem _ (l k) (mem_range_self k)).trans ?_
    simp
  have hσo : ∀ i ∉ range l, σ i ∉ range u := fun i hi ⟨k, hk⟩ =>
    hi ⟨k, σ.injective ((hσ k).trans hk)⟩
  have hec : ContinuousOn e W := he.continuousOn
  have hFc : ∀ k, ContinuousOn (e ∘ F (j k)) closedStrip := fun k =>
    hec.comp (hP.continuousOn _ (mem_range_self k)) (hFW k)
  have hQr : Q ⊆ range D'.inclusion := fun q hq => by
    obtain ⟨x, rfl⟩ := h.subset_range hq
    exact ⟨e x, heι x (hQW hq)⟩
  have hι := D.isDiagram.complexStructure.isEmbedding
  have hι' := D'.isDiagram.complexStructure.isEmbedding
  refine ⟨hQr, ⟨range ∘ D'.lower, range ∘ D'.upper ∘ σ, l,
    extend l (fun k => e ∘ F (j k)) fun _ _ => D'.basepoint, rfl, ?_, hlinj, fun k w hw => ?_, ?_⟩,
    hlow.inter_closure_subset hι hι' h.subset_range hQr h.lower_inter,
    hupp.inter_closure_subset hι hι' h.subset_range hQr h.upper_inter⟩
  · rw [← comp_assoc]
    exact σ.surjective.range_comp _
  · rw [hlinj.extend_apply]
    exact (heι _ (hFW k hw)).trans (hF k w hw)
  rw [hQ]
  have hbW : D.basepoint ∈ W := hQW hP.basepoint_mem
  have hbase : D'.basepoint = e D.basepoint := hi' (hz.trans (heι _ hbW).symm)
  have hmem : ∀ x ∈ W, e x ∈ e '' (D.inclusion ⁻¹' Q) ↔ x ∈ D.inclusion ⁻¹' Q := fun x hx =>
    hinj.mem_image_iff hQW hx
  refine
    { isOpen := Brouwer.isOpen_image_of_injOn_of_charts (E := ℂ) (F := ℂ) rfl
        (fun x => ⟨_, mem_chart_source ℂ x⟩) (fun x => ⟨_, mem_chart_source ℂ x⟩) hP.isOpen
        (hec.mono hQW) (hinj.mono hQW)
      continuousOn := ?_
      injOn := ?_
      disjoint := ?_
      mem_iff := ?_
      hasLocalDegree := ?_
      isPreconnected := ?_
      lower := ?_
      upper := ?_
      other := fun i hi => disjoint_union_left.2 ⟨hlo i hi, huo _ (hσo i hi)⟩
      basepoint_mem := hbase ▸ mem_image_of_mem e hP.basepoint_mem
      basepoint_notMem := ?_ }
  · rintro _ ⟨k, rfl⟩
    rw [hlinj.extend_apply]
    exact hFc k
  · rintro _ ⟨k, rfl⟩
    rw [hlinj.extend_apply]
    exact hinj.comp (hP.injOn _ (mem_range_self k)) (hFW k)
  · rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ hkk
    simp only [onFun, hlinj.extend_apply]
    refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', hww⟩
    exact disjoint_left.1 (hP.disjoint (mem_range_self k) (mem_range_self k') fun h' =>
      hkk (congrArg l (hj h'))) ⟨w, hw, rfl⟩ ⟨w', hw', hinj (hFW k' hw') (hFW k hw) hww⟩
  · rintro _ ⟨k, rfl⟩ w hw
    rw [hlinj.extend_apply]
    exact (hmem _ (hFW k hw)).trans (hP.mem_iff _ (mem_range_self k) w hw)
  · rintro _ ⟨k, rfl⟩
    rw [hlinj.extend_apply]
    have hnhds : ∀ᶠ z in 𝓝 (1 / 2 : ℂ), z ∈ openStrip :=
      isOpen_openStrip.mem_nhds (by norm_num [openStrip])
    have hx := hFW k hhalf
    refine hasLocalDegree_comp (hP.hasLocalDegree _ (mem_range_self k)) ?_
      ((he _ hx).mdifferentiableAt (hW.mem_nhds hx)) ?_ (hor _ hx)
    · filter_upwards [hnhds] with z hz
      exact ((hP.continuousOn _ (mem_range_self k)).mono openStrip_subset_closedStrip).continuousAt
        (isOpen_openStrip.mem_nhds hz)
    · filter_upwards [hW.mem_nhds hx] with x hx
      exact hec.continuousAt (hW.mem_nhds hx)
  · have h1 : e '' (D.inclusion ⁻¹' Q) \ ⋃ i ∈ range l,
        extend l (fun k => e ∘ F (j k)) (fun _ _ => D'.basepoint) i '' midLine =
        e '' (D.inclusion ⁻¹' Q \ ⋃ i ∈ range j, F i '' midLine) := by
      have hm : ∀ k, F (j k) '' midLine ⊆ W := fun k =>
        (image_mono fun w hw => hw.1).trans (hFW k).image_subset
      simp only [biUnion_range, hlinj.extend_apply, image_comp]
      rw [← image_iUnion]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨x, hx, rfl⟩, hn⟩
        exact ⟨x, ⟨hx, fun h' => hn (mem_image_of_mem e h')⟩, rfl⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨mem_image_of_mem e hx.1, fun h' =>
          hx.2 ((hinj.mem_image_iff (iUnion_subset hm) (hQW hx.1)).1 h')⟩
    rw [h1]
    exact hP.isPreconnected.image _ (hec.mono (sdiff_subset.trans hQW))
  · rintro _ ⟨k, rfl⟩
    rw [hlinj.extend_apply]
    exact hl k
  · rintro _ ⟨k, rfl⟩
    rw [hlinj.extend_apply, comp_apply, comp_apply, hσ]
    exact hu k
  · rintro _ ⟨k, rfl⟩
    rw [hlinj.extend_apply, hbase, image_comp, hinj.mem_image_iff (hFW k).image_subset hbW]
    exact hP.basepoint_notMem _ (mem_range_self k)

end FurtherProofs.ContactClass
