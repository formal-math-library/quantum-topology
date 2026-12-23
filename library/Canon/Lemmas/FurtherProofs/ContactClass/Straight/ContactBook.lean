/-
Contact diagrams with their open books.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.OffStrips
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.InnerPage
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Room

/-!
# Contact diagrams with their open books

The Heegaard surface of a contact diagram consists of two pages of its open book.  The closed page
of angle `π` leaves room for the circles of every diagram of this book.

## Main definitions

* `FurtherProofs.ContactClass.IsContactBook L π H D F`: the diagram `D` with the page turn `H` and
  the strips `F`.

## Main results

* `FurtherProofs.ContactClass.IsContactBook.isPage`: the page on the surface.
* `FurtherProofs.ContactClass.IsContactBook.leavesRoom`: the room for the circles.
* `FurtherProofs.ContactClass.IsBookDiagram.isContactBook`: diagrams with thin strips.
* `FurtherProofs.ContactClass.exists_isContactBook`: the open book of a contact diagram.
-/

open Set Function Filter Topology Metric FloerAnalysis FloerAnalysis.Contact HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (IsPageTurn IsArcBasis arc push)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {H : ℝ → M ≃ₜ M}

/-- The pages of angles `π` and `0` are disjoint. -/
theorem disjoint_openPage_neg : Disjoint (openPage L (-π)) (openPage L π) :=
  Set.disjoint_left.2 fun q hq hq' => by
    have h1 : -π q = -1 := hq.1
    rw [show π q = -1 from hq'.1] at h1
    norm_num at h1

/-- The half turns forwards and back exchange the page of angle `π` with that of angle `0`. -/
theorem halfTurn_mem_openPage_iff (hH : IsPageTurn L π H) (q : M) :
    (H Real.pi q ∈ openPage L (-π) ↔ q ∈ openPage L π) ∧
      ((H Real.pi).symm q ∈ openPage L (-π) ↔ q ∈ openPage L π) := by
  obtain ⟨-, -, hB, hπ⟩ := hH
  have hB' : ∀ q, H Real.pi q ∈ ⋃ i, range (L i) ↔ q ∈ ⋃ i, range (L i) := fun q => ⟨fun h => by
    rwa [(H Real.pi).injective (hB Real.pi _ h)] at h, fun h => by rwa [hB _ _ h]⟩
  have key : ∀ (ρ : M → ℂ), (∀ q ∉ ⋃ i, range (L i), ρ (H Real.pi q) = -ρ q) → ∀ q,
      H Real.pi q ∈ openPage L (-ρ) ↔ q ∈ openPage L ρ := fun ρ hρ q => by
    by_cases hq : q ∈ ⋃ i, range (L i)
    · exact iff_of_false (fun h => h.2 ((hB' q).2 hq)) fun h => h.2 hq
    · simp only [openPage, Set.mem_sdiff, mem_ofPred_eq, Pi.neg_apply, hB', hρ q hq, neg_neg]
  have hneg : ∀ q ∉ ⋃ i, range (L i), π (H Real.pi q) = -π q := fun q hq => by
    rw [hπ _ q hq, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul]
  refine ⟨key π hneg q, ?_⟩
  have h := key (-π) (fun q hq => by simp only [Pi.neg_apply, hneg q hq]) ((H Real.pi).symm q)
  rw [neg_neg, Homeomorph.apply_symm_apply] at h
  exact h.symm

/-- Curves on the closed page with their images under a half turn, on the other page. -/
theorem openPage_sdiff_eq {K : M ≃ₜ M} (hK : ∀ q, K q ∈ openPage L (-π) ↔ q ∈ openPage L π)
    {ι : Type*} {A : ι → Set M} (hA : ∀ i, Disjoint (openPage L (-π)) (A i)) :
    openPage L (-π) \ ⋃ i, (A i ∪ K '' A i) = K '' (openPage L π \ ⋃ i, A i) := by
  refine Subset.antisymm (fun q hq => ?_) ?_
  · obtain ⟨y, rfl⟩ := K.surjective q
    refine mem_image_of_mem _ ⟨(hK y).1 hq.1, fun hc => hq.2 ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hc
    exact mem_iUnion.2 ⟨i, Or.inr (mem_image_of_mem _ hi)⟩
  · rintro _ ⟨y, hy, rfl⟩
    have h1 := (hK y).2 hy.1
    refine ⟨h1, fun hc => hy.2 ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hc
    exact mem_iUnion.2 ⟨i, K.injective.mem_set_image.1
      (hi.resolve_left (Set.disjoint_left.1 (hA i) h1))⟩

/-- On the closed page curves of this page with their images under a half turn are the curves. -/
theorem mem_union_image_iff {K : M ≃ₜ M} (hK : ∀ q, K q ∈ openPage L (-π) ↔ q ∈ openPage L π)
    (hKB : ∀ q ∈ ⋃ i, range (L i), K q = q) {A : Set M}
    (hA : A ⊆ openPage L π ∪ ⋃ i, range (L i)) {q : M} (hq : q ∉ openPage L (-π)) :
    q ∈ A ∪ K '' A ↔ q ∈ A := by
  refine ⟨fun h => h.elim id ?_, Or.inl⟩
  rintro ⟨y, hy, rfl⟩
  rcases hA hy with h | h
  · exact absurd ((hK y).2 h) hq
  · rwa [hKB y h]

variable [T2Space M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The diagram `D` is the contact diagram for the open book with binding `L` and angle `π`, the
page turn `H` and the strips `F` about a basis of arcs. -/
structure IsContactBook (L : Knot.Link (𝓡 3) M n) (π : M → ℂ) (H : ℝ → M ≃ₜ M)
    (D : AnalyticDiagram (-o)) (F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M) : Prop where
  isOpenBook : Manifold3.IsSupportingOpenBook.IsOpenBook o L π
  upperBody_eq : D.upperBody = {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (π q).im}
  lowerBody_eq : D.lowerBody = {q | q ∈ ⋃ i, range (L i) ∨ (π q).im ≤ 0}
  isPageTurn : IsPageTurn L π H
  isArcBasis : IsArcBasis L ({q | π q = -1} \ ⋃ i, range (L i)) F
  range_upper : ∀ i, range (D.inclusion ∘ D.upper i) = arc (F i) ∪ H Real.pi ⁻¹' arc (F i)
  range_lower : ∀ i, range (D.inclusion ∘ D.lower i) = push (F i) ∪ H Real.pi '' push (F i)
  basepoint_mem : D.inclusion D.basepoint ∈
    ({q | π q = -1} \ ⋃ i, range (L i)) \ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1) 1)

namespace IsContactBook

variable {D : AnalyticDiagram (-o)} {F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M}

/-- The page of angle `π` is a page of the surface. -/
theorem isPage (h : IsContactBook L π H D F) :
    IsPage (range ∘ D.lower) (range ∘ D.upper) D.basepoint univ (D.inclusion ⁻¹' openPage L π)
        (fun i => stripMap D.inclusion (F i)) ∧
      ∀ i, ∀ w ∈ closedStrip, D.inclusion (stripMap D.inclusion (F i) w) = F i (w.re, w.im) :=
  isPage_of_isPageTurn h.isOpenBook h.upperBody_eq h.lowerBody_eq h.isPageTurn h.isArcBasis
    h.range_upper h.range_lower h.basepoint_mem

/-- The surface consists of the binding and two pages. -/
theorem range_inclusion (h : IsContactBook L π H D F) :
    range D.inclusion = (⋃ i, range (L i)) ∪ openPage L π ∪ openPage L (-π) := by
  rw [D.isDiagram.complexStructure.range_eq, h.lowerBody_eq, h.upperBody_eq,
    halfBook_inter fun q hq => (h.isOpenBook.1 q hq).2.1]
  ext q
  by_cases hq : q ∈ ⋃ i, range (L i)
  · exact iff_of_true (Or.inl hq) (Or.inl (Or.inl hq))
  · simp only [openPage, mem_ofPred_eq, mem_union, Set.mem_sdiff, hq, not_false_eq_true, and_true,
      Pi.neg_apply, neg_eq_iff_eq_neg, neg_neg, false_or]
    exact or_comm

/-- Graphs over the first coordinate in the strips do not disconnect the page. -/
theorem isPreconnected_sdiff_graph (h : IsContactBook L π H D F) {g : ℝ → ℝ}
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Icc (-1 : ℝ) 1)
    (hg' : ∀ s ∈ Ioo (0 : ℝ) 1, g s ∈ Ioo (-1 : ℝ) 1) :
    IsPreconnected (openPage L π \ ⋃ i, (fun s => F i (s, g s)) '' Icc 0 1) := by
  obtain ⟨hP, hι⟩ := h.isPage
  have he := D.isDiagram.complexStructure.isEmbedding
  have hc := isPreconnected_sdiff_strips (fun i => hP.continuousOn i (mem_univ i))
    (fun i => hP.injOn i (mem_univ i))
    (fun i j hij => hP.disjoint (mem_univ i) (mem_univ j) hij)
    (fun i => isOpen_image_plane isOpen_openStrip
      ((hP.continuousOn i (mem_univ i)).mono openStrip_subset_closedStrip)
      ((hP.injOn i (mem_univ i)).mono openStrip_subset_closedStrip))
    (fun i => hP.mem_iff i (mem_univ i)) (by simpa only [biUnion_univ] using hP.isPreconnected)
    (c := fun _ => {w ∈ closedStrip | w.im = g w.re}) (fun _ w hw => hw.1)
    (fun _ w hw hre => ⟨hre, by rw [mem_preimage, hw.2]; exact hg' _ hre⟩) fun _ w hw hwc => by
      rcases lt_or_ge (g w.re) w.im with h1 | h1
      · exact Or.inl fun t ht h2 => (h1.trans_le ht.1).ne' h2.2
      · refine Or.inr fun t ht h2 => hwc ⟨openStrip_subset_closedStrip hw, ?_⟩
        exact le_antisymm h1 (h2.2.ge.trans ht.2)
  rw [← he.isInducing.isPreconnected_image] at hc
  convert hc using 1
  apply Subset.antisymm
  · rintro q ⟨hq, hqc⟩
    obtain ⟨x, rfl⟩ := h.range_inclusion.ge (Or.inl (Or.inr hq))
    refine ⟨x, ⟨hq, fun hx => hqc ?_⟩, rfl⟩
    obtain ⟨i, w, ⟨hw, hwg⟩, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, w.re, hw.1, by simp only [hι i w hw, hwg]⟩
  · rintro _ ⟨x, ⟨hx, hxc⟩, rfl⟩
    refine ⟨hx, fun hq => hxc ?_⟩
    obtain ⟨i, s, hs, hsx⟩ := mem_iUnion.1 hq
    have hw : (⟨s, g s⟩ : ℂ) ∈ closedStrip := ⟨hs, hg s hs⟩
    exact mem_iUnion.2 ⟨i, _, ⟨hw, rfl⟩, he.injective ((hι i _ hw).trans hsx)⟩

/-- The page of angle `0` is open on the surface. -/
theorem isOpen_preimage_openPage (h : IsContactBook L π H D F) :
    IsOpen (D.inclusion ⁻¹' openPage L (-π)) := by
  have h1 : D.inclusion ⁻¹' openPage L (-π) =
      (D.inclusion ⁻¹' ((⋃ i, range (L i)) ∪ {q | π q = -1}))ᶜ := by
    ext x
    have hx := h.range_inclusion.subset (mem_range_self x)
    refine ⟨fun h2 h3 => ?_, fun h2 => hx.resolve_left fun h3 => h2 (h3.imp id fun h4 => h4.1)⟩
    exact h3.elim h2.2 fun h4 => Set.disjoint_left.1 disjoint_openPage_neg h2 ⟨h4, h2.2⟩
  rw [h1]
  exact ((isClosed_closedPage (fun x hx => (h.isOpenBook.1 x hx).1.continuousAt) _).preimage
    D.isDiagram.complexStructure.isEmbedding.continuous).isOpen_compl

/-- The binding lies in the closure of the page of angle `0` on the surface. -/
theorem preimage_subset_closure (h : IsContactBook L π H D F) :
    D.inclusion ⁻¹' (⋃ i, range (L i)) ⊆ closure (D.inclusion ⁻¹' openPage L (-π)) := by
  obtain ⟨-, -, T, -, hT⟩ := h.isOpenBook
  have hr : openPage L (-π) ⊆ range D.inclusion := h.range_inclusion ▸ subset_union_right
  rw [D.isDiagram.complexStructure.isEmbedding.closure_eq_preimage_closure_image,
    image_preimage_eq_of_subset hr]
  intro q hq
  obtain ⟨j, t, ht⟩ := mem_iUnion.1 hq
  rw [mem_preimage, ← ht]
  refine mem_closure_of_tendsto (f := fun r : ℝ => T j (t, (r : ℂ))) (b := 𝓝[>] 0) ?_ ?_
  · refine ((T.contMDiff j).continuous.comp (f := fun r : ℝ => (t, (r : ℂ)))
      (by fun_prop)).continuousWithinAt.tendsto.trans ?_
    simp [T.core']
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (mem_Ioi.1 hr).ne'
    refine ⟨?_, fun h => ?_⟩
    · show -π _ = -1
      rw [hT j t _ hr0, Complex.norm_real, Real.norm_of_nonneg (mem_Ioi.1 hr).le, div_self hr0]
    · obtain ⟨k, s, hs⟩ := mem_iUnion.1 h
      rw [← T.core' k s] at hs
      exact hr0 (T.injective hs.symm).2.1

/-- **The closed page leaves room** for the circles of every contact diagram of the open book. -/
theorem leavesRoom (h : IsContactBook L π H D F) {D' : AnalyticDiagram (-o)} {H' : ℝ → M ≃ₜ M}
    {F' : Fin (D'.genus + 1 - 1) → ℝ × ℝ → M} (h' : IsContactBook L π H' D' F') {κ : Type*}
    {Z : Set D.Surface} {Ψ : κ → OpenPartialHomeomorph D.Surface ℂ} (hΨ : ∀ j, IsWindow (Ψ j))
    (hΨP : ∀ j, (Ψ j).source ⊆ D.inclusion ⁻¹' openPage L π)
    (hZ : Z ⊆ (D.inclusion ⁻¹' openPage L (-π))ᶜ)
    (hZe : (Z ∩ closure (D.inclusion ⁻¹' openPage L (-π))).Nonempty) :
    LeavesRoom Z Ψ (range fun i => D.inclusion ⁻¹' range (D'.inclusion ∘ D'.lower i))
        (D.inclusion ⁻¹' openPage L (-π))ᶜ ∧
      LeavesRoom Z Ψ (range fun i => D.inclusion ⁻¹' range (D'.inclusion ∘ D'.upper i))
        (D.inclusion ⁻¹' openPage L (-π))ᶜ := by
  have he := D.isDiagram.complexStructure.isEmbedding
  have hr : openPage L (-π) ⊆ range D.inclusion := h.range_inclusion ▸ subset_union_right
  have hdisj := disjoint_openPage_neg (L := L) (π := π)
  -- one kind of circles
  have key : ∀ (K : M ≃ₜ M), (∀ q, K q ∈ openPage L (-π) ↔ q ∈ openPage L π) → ∀ g : ℝ → ℝ,
      (∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Icc (-1 : ℝ) 1) → (∀ s ∈ Ioo (0 : ℝ) 1, g s ∈ Ioo (-1 : ℝ) 1) →
      ∀ c : Fin (D'.genus + 1 - 1) → Set M, (∀ i, c i = (fun s => F' i (s, g s)) '' Icc 0 1 ∪
        K '' ((fun s => F' i (s, g s)) '' Icc 0 1)) →
      LeavesRoom Z Ψ (range fun i => D.inclusion ⁻¹' c i) (D.inclusion ⁻¹' openPage L (-π))ᶜ := by
    intro K hK g hg hg' c hc
    have hA : ∀ i, Disjoint (openPage L (-π)) ((fun s => F' i (s, g s)) '' Icc 0 1) := fun i =>
      Set.disjoint_left.2 fun q hq ⟨s, hs, hsq⟩ => by
        rcases strip_mem h'.isArcBasis i (w := ⟨s, g s⟩) ⟨hs, hg s hs⟩ with h1 | h1
        · exact Set.disjoint_left.1 hdisj hq ⟨hsq ▸ h1, hq.2⟩
        · exact hq.2 (hsq ▸ h1)
    refine ⟨h.isOpen_preimage_openPage.isClosed_compl, hZ, fun j => ?_, ?_, ?_, by
      rwa [compl_compl]⟩
    · refine (image_subset_iff.2 fun w hw => (Ψ j).map_target ?_).trans (interior_maximal
        ((hΨP j).trans fun x hx hx' => Set.disjoint_left.1 hdisj hx' hx) (Ψ j).open_source)
      rw [(hΨ j).target_eq]
      exact closedBall_subset_ball (by norm_num) hw
    · have h1 : ((D.inclusion ⁻¹' openPage L (-π))ᶜ ∪ ⋃₀ range fun i => D.inclusion ⁻¹' c i)ᶜ =
          D.inclusion ⁻¹' (K '' (openPage L π \ ⋃ i, (fun s => F' i (s, g s)) '' Icc 0 1)) := by
        rw [← openPage_sdiff_eq hK hA, compl_union, compl_compl, sUnion_range, ← preimage_iUnion,
          ← preimage_compl, ← preimage_inter, iUnion_congr hc]
        rfl
      rw [h1, ← he.isInducing.isPreconnected_image, image_preimage_eq_of_subset]
      · exact (h'.isPreconnected_sdiff_graph hg hg').image _ K.continuous.continuousOn
      · rw [← openPage_sdiff_eq hK hA]
        exact sdiff_subset.trans hr
    · rintro _ ⟨i, rfl⟩ hi
      have h1 := (hK _).2 (h'.isArcBasis.1 i |>.2.2.1 (mem_image_of_mem (F' i)
        (show ((1 / 2 : ℝ), g (1 / 2)) ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 from
          ⟨by norm_num, hg _ (by norm_num)⟩)))
      obtain ⟨x, hx⟩ := hr h1
      refine hi (show D.inclusion x ∈ c i from ?_) (show D.inclusion x ∈ _ from hx ▸ h1)
      rw [hx, hc]
      exact Or.inr (mem_image_of_mem _ ⟨1 / 2, by norm_num, rfl⟩)
  have hK := halfTurn_mem_openPage_iff h'.isPageTurn
  refine ⟨key (H' Real.pi) (fun q => (hK q).1) (fun s => 2 * s - 1)
      (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) _ h'.range_lower,
    key (H' Real.pi).symm (fun q => (hK q).2) (fun _ => 0) (fun _ _ => by norm_num)
      (fun _ _ => by norm_num) _ fun i => ?_⟩
  rw [h'.range_upper i, ← Homeomorph.image_symm]
  rfl

end IsContactBook

/-- **The diagrams of an open book with strips are contact diagrams.** -/
theorem IsBookDiagram.isContactBook {T : Knot.Tube L} {δ c : ℝ} {D : AnalyticDiagram (-o)}
    {F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M} (h : IsBookDiagram π T δ (H Real.pi) c F D.lowerBody
      D.upperBody (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (D.inclusion D.basepoint)) (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L π)
    (hH : IsPageTurn L π H) : IsContactBook L π H D fun i => contactStrip c (F i) where
  isOpenBook := hB
  upperBody_eq := h.upperBody_eq
  lowerBody_eq := h.lowerBody_eq
  isPageTurn := hH
  isArcBasis := isArcBasis_contactStrip h.abs_lt h.isStripSystem h.nonempty_disc
  range_upper i := by
    rw [arc_contactStrip h.abs_lt]
    exact h.range_upper i
  range_lower i := by
    rw [push_contactStrip h.abs_lt]
    exact h.range_lower i
  basepoint_mem := ⟨h.basepoint_mem.1, fun hw => h.basepoint_mem.2 (by
    obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 hw
    exact mem_iUnion.2 ⟨i, _, contactStrip_coord_mem h.abs_lt hq, he⟩)⟩

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The values of the angle on the binding play no role in an open book. -/
theorem isOpenBook_congr {π' : M → ℂ} (h : Manifold3.IsSupportingOpenBook.IsOpenBook o L π)
    (hπ : ∀ x ∉ ⋃ i, range (L i), π' x = π x) :
    Manifold3.IsSupportingOpenBook.IsOpenBook o L π' := by
  obtain ⟨h1, ⟨p, hp, hp'⟩, T, hT, hT'⟩ := h
  refine ⟨fun x hx => ?_, ⟨p, fun x => (hp x).trans (hπ x x.2).symm, hp'⟩, T, hT,
    fun i t w hw => ?_⟩
  · have hg : π' =ᶠ[𝓝 x] π := by
      filter_upwards [L.isClosed_carrier.isOpen_compl.mem_nhds hx] with y hy using hπ y hy
    rw [hπ x hx, hg.mfderiv_eq]
    exact ⟨(h1 x hx).1.congr_of_eventuallyEq hg, (h1 x hx).2⟩
  · rw [hπ _ (FarFloer.Contact.notMem_iUnion_range_of_ne_zero T i t hw), hT' i t w hw]

/-- The values of the angle on the binding play no role for adapted forms. -/
theorem isAdapted_congr {π' : M → ℂ} (h : Manifold3.IsSupportingOpenBook.IsAdapted o L π α)
    (hπ : ∀ x ∉ ⋃ i, range (L i), π' x = π x) :
    Manifold3.IsSupportingOpenBook.IsAdapted o L π' α := by
  refine ⟨h.1, fun x hx => ?_⟩
  have hg : π' =ᶠ[𝓝 x] π := by
    filter_upwards [L.isClosed_carrier.isOpen_compl.mem_nhds hx] with y hy using hπ y hy
  rw [hπ x hx, hg.mfderiv_eq]
  exact h.2 x hx

/-- The values of the angle on the binding play no role. -/
theorem isSupportingOpenBook_congr {π' : M → ℂ} (h : Manifold3.IsSupportingOpenBook o α L π)
    (hπ : ∀ x ∉ ⋃ i, range (L i), π' x = π x) : Manifold3.IsSupportingOpenBook o α L π' := by
  obtain ⟨hn, hB, α', hα, hα'⟩ := h
  exact ⟨hn, isOpenBook_congr hB hπ, α', hα, isAdapted_congr hα' hπ⟩

/-- **A contact diagram has an open book.** -/
theorem exists_isContactBook {D : AnalyticDiagram (-o)} {x : D.Generator}
    (hx : IsContactDiagram o α D x) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) M n) (π : M → ℂ) (H : ℝ → M ≃ₜ M)
      (F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M), Manifold3.IsSupportingOpenBook o α L π ∧
      (∀ x ∈ L.carrier, π x = 0) ∧ IsContactBook L π H D F ∧
      SymmetricProductSpace.mk (fun i => stripMap D.inclusion (F i) (1 / 2)) = x.1 := by
  classical
  obtain ⟨n, L, ρ, hb, hup, hlow, H, F, p, hH, hF, hupper, hlower, hz, hp, hpx⟩ := hx
  set π : M → ℂ := fun q => if q ∈ ⋃ i, range (L i) then 0 else ρ q
  have hπ : ∀ q ∉ ⋃ i, range (L i), π q = ρ q := fun q hq => if_neg hq
  have hb' := isSupportingOpenBook_congr hb hπ
  have hP : {q | ρ q = -1} \ ⋃ i, range (L i) = {q | π q = -1} \ ⋃ i, range (L i) := by
    ext q
    exact and_congr_left fun hq => by simp only [mem_ofPred_eq, hπ q hq]
  have hh : ∀ r : ℂ → Prop, {q | q ∈ ⋃ i, range (L i) ∨ r (ρ q)} =
      {q | q ∈ ⋃ i, range (L i) ∨ r (π q)} := fun r => by
    ext q
    exact or_congr_right' fun hq => by rw [hπ q hq]
  rw [hP] at hF hz
  have h : IsContactBook L π H D F := ⟨hb'.2.1, hup.trans (hh fun z => 0 ≤ z.im),
    hlow.trans (hh fun z => z.im ≤ 0), ⟨hH.1, hH.2.1, hH.2.2.1, fun t q hq => by
      rw [hπ q hq, hπ, hH.2.2.2 t q hq]
      exact fun hc => hq ((H t).injective (hH.2.2.1 t _ hc) ▸ hc)⟩, hF, hupper, hlower, hz⟩
  refine ⟨n, L, π, H, F, hb', fun q hq => if_pos hq, h, ?_⟩
  rw [← hpx]
  refine congrArg _ (funext fun i => D.isDiagram.complexStructure.isEmbedding.injective ?_)
  rw [h.isPage.2 i _ (by norm_num [closedStrip]), hp i]
  norm_num

end FurtherProofs.ContactClass
