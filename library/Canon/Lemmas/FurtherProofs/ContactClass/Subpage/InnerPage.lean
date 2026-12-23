/-
Free pages of contact diagrams.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FurtherProofs.ContactClass.ContactPage
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.BookDiagram
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.DoubledPage
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.FreeOff
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.StripChange

/-!
# Inner pages

An open part of the page of a contact diagram that some of the strips cross is a free page of the
diagram when the rest of the page reaches the binding.

## Main definitions

* `FurtherProofs.ContactClass.IsInnerPage L π F j σ Q`: such a part of the page.
* `FurtherProofs.ContactClass.innerStrip f σ`: the part of a strip in it.

## Main results

* `FurtherProofs.ContactClass.IsInnerPage.hasFreePage_of_graphs`: inner pages are free.
* `FurtherProofs.ContactClass.IsInnerPage.hasFreePage`: the same for contact diagrams.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Contact HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (arc push IsArcBasis IsPageTurn)

/-- A path that leaves a closed set joins its start in the set to a point of the edge. -/
theorem exists_joinedIn_of_notMem {X : Type*} [TopologicalSpace X] {C U : Set X} (hC : IsClosed C)
    {x y : X} (h : JoinedIn U x y) (hx : x ∈ C) (hy : y ∉ C) :
    ∃ p ∈ closure Cᶜ, JoinedIn (C ∩ U) x p := by
  obtain ⟨γ, hγU⟩ := h
  have hγ : Continuous γ.extend := γ.continuous_extend
  let A : Set ℝ := Icc 0 1 ∩ γ.extend ⁻¹' Cᶜ
  have hA1 : (1 : ℝ) ∈ A := ⟨by simp, by simpa using hy⟩
  have hAb : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  have h0 : 0 ≤ sInf A := le_csInf ⟨1, hA1⟩ fun t ht => ht.1.1
  have h1 : sInf A ≤ 1 := csInf_le hAb hA1
  have hlt : ∀ t ∈ Ico 0 (sInf A), γ.extend t ∈ C := fun t ht => by
    by_contra hn
    exact ht.2.not_ge (csInf_le hAb ⟨⟨ht.1, ht.2.le.trans h1⟩, hn⟩)
  have hle : ∀ t ∈ Icc 0 (sInf A), γ.extend t ∈ C := fun t ht => by
    rcases ht.2.lt_or_eq with h | rfl
    · exact hlt t ⟨ht.1, h⟩
    · rcases h0.eq_or_lt with h | h
      · rw [← h]
        simpa using hx
      · refine hC.closure_subset_iff.2 (image_subset_iff.2 hlt) ?_
        refine hγ.continuousWithinAt.mem_closure_image (s := Ico 0 (sInf A)) ?_
        rw [closure_Ico h.ne]
        exact ht
  refine ⟨γ.extend (sInf A), ?_, JoinedIn.ofLine (f := fun t => γ.extend (t * sInf A)) (by fun_prop)
    (by simp) (by simp) ?_⟩
  · exact closure_mono (image_subset_iff.2 fun t ht => ht.2)
      (hγ.continuousWithinAt.mem_closure_image (csInf_mem_closure ⟨1, hA1⟩ hAb))
  · rintro _ ⟨t, ht, rfl⟩
    have h2 := mul_nonneg ht.1 h0
    have h3 := mul_le_of_le_one_left h0 ht.2
    refine ⟨hle _ ⟨h2, h3⟩, ?_⟩
    dsimp only
    rw [γ.extend_apply ⟨h2, h3.trans h1⟩]
    exact hγU _

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

section Diagram

variable [T2Space M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  (D : AnalyticDiagram o)

/-- The surface of a diagram is connected. -/
theorem connectedSpace_surface : ConnectedSpace D.Surface := by
  have hS := D.isDiagram.complexStructure
  have h := D.isDiagram.isPointed.isHeegaardSplitting.isConnected_inter
  rw [← hS.range_eq, ← image_univ] at h
  have := hS.isEmbedding.isInducing.isPreconnected_image.1 h.isPreconnected
  exact { isPreconnected_univ := this, toNonempty := inferInstance }

/-- The circles of one kind do not disconnect the surface of a diagram. -/
theorem isConnected_compl_circles :
    IsConnected (⋃ i, range (D.lower i))ᶜ ∧ IsConnected (⋃ i, range (D.upper i))ᶜ := by
  have hS := D.isDiagram.complexStructure
  have hP := D.isDiagram.isPointed
  have key : ∀ c : Fin (D.genus + 1 - 1) → Circle → D.Surface, D.basepoint ∉ ⋃ i, range (c i) →
      (∀ x ∈ (D.lowerBody ∩ D.upperBody) \ Manifold3.circleSet fun i => D.inclusion ∘ c i,
        ∃! i : Fin 1, D.inclusion D.basepoint ∈ connectedComponentIn ((D.lowerBody ∩ D.upperBody) \
          Manifold3.circleSet fun i => D.inclusion ∘ c i) x) → IsConnected (⋃ i, range (c i))ᶜ := by
    intro c hz hc
    refine ⟨⟨_, hz⟩, ?_⟩
    have himg : D.inclusion '' (⋃ i, range (c i))ᶜ = (D.lowerBody ∩ D.upperBody) \
        Manifold3.circleSet fun i => D.inclusion ∘ c i := by
      rw [image_compl_eq_range_sdiff_image hS.isEmbedding.injective, hS.range_eq, image_iUnion]
      simp only [← range_comp, Manifold3.circleSet]
    rw [← hS.isEmbedding.isInducing.isPreconnected_image, himg]
    refine isPreconnected_of_forall (D.inclusion D.basepoint) fun x hx => ?_
    obtain ⟨i, hi, -⟩ := hc x hx
    exact ⟨_, connectedComponentIn_subset _ x, hi, mem_connectedComponentIn hx,
      isPreconnected_connectedComponentIn⟩
  have hz := (hP.basepoint_mem 0).2
  refine ⟨key D.lower (fun h => hz (Or.inl ?_)) hP.lower_component,
    key D.upper (fun h => hz (Or.inr ?_)) hP.upper_component⟩ <;>
  · obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, u, congrArg D.inclusion hu⟩

end Diagram

variable {n d : ℕ} {κ : Type*}

/-- The part `Q` of the page of angle `π` of the open book with binding `L` is an *inner page*: it
is open in the page and stays away from the binding; the strips `F (j k)` cross it, between the
values `σ k 0` and `σ k 1` of their first coordinates, and the others miss it; their middle lines do
not disconnect it, and every other point of the page is joined to the binding off `Q`. -/
structure IsInnerPage (L : Knot.Link (𝓡 3) M n) (π : M → ℂ) (F : Fin d → ℝ × ℝ → M)
    (j : κ → Fin d) (σ : κ → ℝ → ℝ) (Q : Set M) : Prop where
  exists_isOpen : ∃ O, IsOpen O ∧ Q = O ∩ ({q | π q = -1} \ ⋃ i, range (L i))
  closure_subset : closure Q ⊆ {q | π q = -1} \ ⋃ i, range (L i)
  injective : Injective j
  isStripChange : ∀ k, IsStripChange (σ k)
  mem_iff : ∀ k, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F (j k) p ∈ Q ↔ p.1 ∈ Ioo (σ k 0) (σ k 1)
  mem_of_mem_closure : ∀ k, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F (j k) p ∈ closure Q →
    p.1 ∈ Icc (σ k 0) (σ k 1)
  notMem_closure : ∀ i ∉ range j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F i p ∉ closure Q
  isPreconnected : IsPreconnected (Q \ ⋃ k, arc (F (j k)))
  exists_isPreconnected : ∀ x ∈ {q | π q = -1} \ closure Q,
    ∃ T ⊆ ((⋃ i, range (L i)) ∪ {q | π q = -1}) \ closure Q,
      IsPreconnected T ∧ x ∈ T ∧ (T ∩ ⋃ i, range (L i)).Nonempty

/-- The part of the strip `f` between the values `σ 0` and `σ 1` of the first coordinate. -/
def innerStrip (f : ℝ × ℝ → M) (σ : ℝ → ℝ) (w : ℂ) : M :=
  f ((changeStrip σ w).re, (changeStrip σ w).im)

variable {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}

/-- The closed pages are closed. -/
theorem isClosed_closedPage [T2Space M] (hπ : ∀ x ∉ ⋃ i, range (L i), ContinuousAt π x) (a : ℂ) :
    IsClosed ((⋃ i, range (L i)) ∪ {q | π q = a}) := by
  have hL : IsClosed (⋃ i, range (L i)) :=
    isClosed_iUnion_of_finite fun i => (L.isCompact_range i).isClosed
  have h1 : ContinuousOn π (⋃ i, range (L i))ᶜ := fun x hx => (hπ x hx).continuousWithinAt
  have h2 := h1.isOpen_inter_preimage hL.isOpen_compl (isOpen_compl_singleton (x := a))
  rw [← isOpen_compl_iff]
  convert h2 using 1
  ext x
  simp

/-- A homeomorphism that fixes the binding and turns all pages by a half doubles the page of angle
`π`. -/
theorem isDoubling_of_turn [T2Space M] (hπ : ∀ x ∉ ⋃ i, range (L i), ContinuousAt π x) {K : M ≃ₜ M}
    (hK : ∀ q ∈ ⋃ i, range (L i), K q = q) (hK' : ∀ q ∉ ⋃ i, range (L i), π (K q) = -π q) :
    IsDoubling ((⋃ i, range (L i)) ∪ {q | π q = -1}) ((⋃ i, range (L i)) ∪ {q | π q = 1}) K where
  isClosed := isClosed_closedPage hπ _
  isClosed' := isClosed_closedPage hπ _
  image_eq := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      by_cases hB : y ∈ ⋃ i, range (L i)
      · exact Or.inl ((hK y hB).symm ▸ hB)
      · refine Or.inr ?_
        rw [mem_ofPred_eq, hK' y hB, show π y = -1 from hy.resolve_left hB, neg_neg]
    · intro hx
      by_cases hB : x ∈ ⋃ i, range (L i)
      · exact ⟨x, Or.inl hB, hK x hB⟩
      · refine ⟨K.symm x, Or.inr ?_, K.apply_symm_apply x⟩
        have h1 : K.symm x ∉ ⋃ i, range (L i) := fun h => hB (by
          have := hK _ h
          rw [K.apply_symm_apply] at this
          exact this ▸ h)
        have h2 := hK' _ h1
        rw [K.apply_symm_apply, show π x = 1 from hx.resolve_left hB] at h2
        exact neg_eq_iff_eq_neg.1 h2.symm
  apply_eq x hx := hK x (by
    by_contra hB
    have h1 : π x = -1 := hx.1.resolve_left hB
    rw [show π x = 1 from hx.2.resolve_left hB] at h1
    norm_num [Complex.ext_iff] at h1)

namespace IsInnerPage

variable {j : κ → Fin d} {σ : κ → ℝ → ℝ} {F : Fin d → ℝ × ℝ → M} {Q : Set M}

/-- A change of strips carries the interval of the first coordinate to the part in the page. -/
theorem mem_Ioo_iff (hQ : IsInnerPage L π F j σ Q) (k : κ) {w : ℂ} (hw : w ∈ closedStrip) :
    innerStrip (F (j k)) (σ k) w ∈ Q ↔ w.re ∈ Ioo (0 : ℝ) 1 := by
  have h := (hQ.isStripChange k).strictMonoOn
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  rw [innerStrip, hQ.mem_iff k _ ((hQ.isStripChange k).mapsTo_changeStrip hw)]
  exact and_congr (h.lt_iff_lt h01.1 hw.1) (h.lt_iff_lt hw.1 h01.2)

/-- On an inner page the middle line of the inner strip is that of the strip. -/
theorem mem_arc_iff (hQ : IsInnerPage L π F j σ Q) (k : κ) {x : M} (hx : x ∈ Q) :
    x ∈ arc (F (j k)) ↔ x ∈ innerStrip (F (j k)) (σ k) '' midLine := by
  have e := (hQ.isStripChange k).apply_half
  have hval : ∀ w : ℂ, w.im = 0 → innerStrip (F (j k)) (σ k) w = F (j k) (σ k w.re, 0) := by
    intro w hw
    rw [innerStrip, ContactClass.changeStrip, hw, add_zero, e]
    norm_num
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one (hQ.isStripChange k).continuousOn
      (Ioo_subset_Icc_self ((hQ.mem_iff k _ ⟨hs, by norm_num⟩).1 hx))
    refine ⟨(t : ℂ), ⟨⟨by simpa using ht, by simp⟩, by simp⟩, ?_⟩
    rw [hval _ (by simp), Complex.ofReal_re]
  · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
    exact ⟨_, (hQ.isStripChange k).mapsTo hw.1, (hval w hw0).symm⟩

variable [T2Space M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {D : AnalyticDiagram o} {j : κ → Fin (D.genus + 1 - 1)} {F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M}

/-- An inner page of a page of a diagram is a page. -/
theorem hasPage (hQ : IsInnerPage L π F j σ Q) {J : Set (Fin (D.genus + 1 - 1))}
    (hj : range j ⊆ J) {P : Set M} (hP : P ⊆ {q | π q = -1} \ ⋃ i, range (L i))
    (hQP : closure Q ⊆ P) (hr : P ⊆ range D.inclusion)
    (h : IsPage (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (D.inclusion ⁻¹' P)
      fun i => stripMap D.inclusion (F i))
    (hF : ∀ i, ∀ w ∈ closedStrip, D.inclusion (stripMap D.inclusion (F i) w) = F i (w.re, w.im))
    (hz : D.inclusion D.basepoint ∈ Q) :
    HasPage D Q fun k => innerStrip (F (j k)) (σ k) := by
  have hQP' : Q ⊆ P := subset_closure.trans hQP
  have hσ : ∀ k, extend j σ (fun _ => id) (j k) = σ k := fun k => hQ.injective.extend_apply _ _ k
  have hG : ∀ k, ∀ w ∈ closedStrip, D.inclusion (stripMap D.inclusion (F (j k))
      (changeStrip (σ k) w)) = innerStrip (F (j k)) (σ k) w := fun k w hw =>
    hF _ _ ((hQ.isStripChange k).mapsTo_changeStrip hw)
  -- the curves in the strips come to the edge from inside
  have key : ∀ {c : Set D.Surface} {g : ℝ → ℝ}, Continuous g → MapsTo g (Icc 0 1) (Icc (-1) 1) →
      ∀ i, (i ∈ J → c ∩ D.inclusion ⁻¹' P = stripMap D.inclusion (F i) ''
        {w ∈ closedStrip | w.im = g w.re} ∩ D.inclusion ⁻¹' P) →
      (i ∉ J → Disjoint c (D.inclusion ⁻¹' P)) →
      c ∩ closure (D.inclusion ⁻¹' Q) ⊆ closure (c ∩ D.inclusion ⁻¹' Q) := by
    rintro c g hg hgm i hc hcJ x ⟨hxc, hx⟩
    have hxQ : D.inclusion x ∈ closure Q :=
      D.isDiagram.complexStructure.isEmbedding.continuous.closure_preimage_subset Q hx
    have hi : i ∈ J := by
      by_contra hi
      exact Set.disjoint_left.1 (hcJ hi) hxc (hQP hxQ)
    obtain ⟨⟨w, ⟨hw, hwg⟩, rfl⟩, -⟩ := (hc hi).le ⟨hxc, hQP hxQ⟩
    rw [hF i w hw] at hxQ
    obtain ⟨k, rfl⟩ : i ∈ range j := by
      by_contra hi
      exact hQ.notMem_closure i hi (w.re, w.im) ⟨hw.1, hw.2⟩ hxQ
    have hs := hQ.isStripChange k
    have hwk := hQ.mem_of_mem_closure k (w.re, w.im) ⟨hw.1, hw.2⟩ hxQ
    have hsub : Icc (σ k 0) (σ k 1) ⊆ Icc 0 1 :=
      Icc_subset_Icc (hs.mapsTo (by simp)).1 (hs.mapsTo (by simp)).2
    have hl : MapsTo (fun s : ℝ => (⟨s, g s⟩ : ℂ)) (Icc 0 1) closedStrip := fun s hs =>
      ⟨hs, hgm hs⟩
    have h1 : ContinuousOn (fun s : ℝ => stripMap D.inclusion (F (j k)) ⟨s, g s⟩)
        (Icc (σ k 0) (σ k 1)) := by
      refine ((h.continuousOn (j k) hi).comp ?_ hl).mono hsub
      exact (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_id.prodMk hg)).continuousOn
    have h2 := (h1 w.re hwk).mono Ioo_subset_Icc_self |>.mem_closure_image (by
      rwa [closure_Ioo (hs.strictMonoOn (by simp) (by simp) one_pos).ne])
    rw [show (⟨w.re, g w.re⟩ : ℂ) = w from Complex.ext rfl hwg.symm] at h2
    refine closure_mono (image_subset_iff.2 fun s hs => ?_) h2
    have hs1 := hsub (Ioo_subset_Icc_self hs)
    have h3 : D.inclusion (stripMap D.inclusion (F (j k)) ⟨s, g s⟩) ∈ Q := by
      rw [hF _ _ (hl hs1)]
      exact (hQ.mem_iff k (s, g s) ⟨hs1, hgm hs1⟩).2 hs
    exact ⟨((hc hi).ge ⟨⟨_, ⟨hl hs1, rfl⟩, rfl⟩, hQP' h3⟩).1, h3⟩
  refine ⟨hQP'.trans hr, ⟨range ∘ D.lower, range ∘ D.upper, j, fun i w => stripMap D.inclusion (F i)
    (changeStrip (extend j σ (fun _ => id) i) w), rfl, rfl, hQ.injective, fun k w hw => ?_,
    h.changeStrip hj (preimage_mono hQP') ?_ hz ?_ ?_ ?_ ?_ ?_⟩,
    fun i => key (g := fun s => 2 * s - 1) (by fun_prop) (fun s hs => ?_) i (h.lower i)
      fun hi => (h.other i hi).mono_left subset_union_left,
    fun i => key (g := fun _ => 0) continuous_const (fun _ _ => by norm_num) i (h.upper i)
      fun hi => (h.other i hi).mono_left subset_union_right⟩
  · dsimp only
    rw [hσ]
    exact hG k w hw
  · obtain ⟨O, hO, hQO⟩ := hQ.exists_isOpen
    have : D.inclusion ⁻¹' Q = D.inclusion ⁻¹' O ∩ D.inclusion ⁻¹' P := by
      rw [← preimage_inter]
      congr 1
      exact Subset.antisymm (fun x hx => ⟨(hQO.le hx).1, hQP' hx⟩)
        fun x hx => hQO.ge ⟨hx.1, hP hx.2⟩
    rw [this]
    exact (hO.preimage D.isDiagram.complexStructure.isEmbedding.continuous).inter h.isOpen
  · rintro _ ⟨k, rfl⟩
    rw [hσ]
    exact hQ.isStripChange k
  · rintro _ ⟨k, rfl⟩ w hw
    rw [hσ, mem_preimage, hG k w hw]
    exact hQ.mem_Ioo_iff k hw
  · have hι := D.isDiagram.complexStructure.isEmbedding
    rw [← hι.isInducing.isPreconnected_image]
    convert hQ.isPreconnected using 1
    rw [image_sdiff hι.injective, image_preimage_eq_of_subset (hQP'.trans hr)]
    ext x
    refine and_congr_right fun hx => not_congr ?_
    simp only [biUnion_range, image_iUnion, mem_iUnion, hσ]
    refine exists_congr fun k => ?_
    rw [hQ.mem_arc_iff k hx, image_image]
    refine Eq.to_iff (congrArg (x ∈ ·) (image_congr fun w hw => hG k w hw.1))
  · rintro _ ⟨k, rfl⟩ w hw - hwQ
    rw [mem_preimage, hF _ w hw] at hwQ
    rw [hσ]
    exact (hQ.mem_iff k (w.re, w.im) ⟨hw.1, hw.2⟩).1 hwQ
  · rintro i ⟨hiJ, hi⟩
    refine Set.disjoint_left.2 fun x hx hxQ => ?_
    have key : ∀ W ⊆ closedStrip, x ∉ stripMap D.inclusion (F i) '' W := by
      rintro W hW ⟨w, hw, rfl⟩
      rw [mem_preimage, hF i w (hW hw)] at hxQ
      exact hQ.notMem_closure i hi (w.re, w.im) ⟨(hW hw).1, (hW hw).2⟩ (subset_closure hxQ)
    rcases hx with hx | hx
    · exact key _ (fun w hw => hw.1) ((h.lower i hiJ).le ⟨hx, hQP' hxQ⟩).1
    · exact key _ (fun w hw => hw.1) ((h.upper i hiJ).le ⟨hx, hQP' hxQ⟩).1
  · constructor <;> linarith [hs.1, hs.2]

/-- **Inner pages are free.**  An inner page of the page of a diagram of an open book that contains
the basepoint is a free page of the diagram, if the circles lie over graphs in the strips of a basis
and those that meet the inner page are the middle lines and the diagonals. -/
theorem hasFreePage_of_graphs {D : AnalyticDiagram (-o)} {j : κ → Fin (D.genus + 1 - 1)}
    {F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M} (hQ : IsInnerPage L π F j σ Q)
    (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L π)
    (hup : D.upperBody = {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (π q).im})
    (hlow : D.lowerBody = {q | q ∈ ⋃ i, range (L i) ∨ (π q).im ≤ 0})
    {H : ℝ → M ≃ₜ M} (hH : IsPageTurn L π H)
    (hF : IsArcBasis L ({q | π q = -1} \ ⋃ i, range (L i)) F)
    {J : Set (Fin (D.genus + 1 - 1))} (hj : range j ⊆ J)
    (hJ : Nonempty (Fin (D.genus + 1 - 1)) → J.Nonempty) {r : ℝ} (hr : r < 1)
    {a b : Fin (D.genus + 1 - 1) → ℝ → ℝ} (hac : ∀ i, Continuous (a i))
    (hbc : ∀ i, Continuous (b i)) (ha : ∀ i ∈ J, ∀ s, a i s = 2 * s - 1)
    (hb : ∀ i ∈ J, ∀ s, b i s = 0) (har : ∀ i ∉ J, ∀ s, |a i s| ≤ r)
    (hbr : ∀ i ∉ J, ∀ s, |b i s| ≤ r)
    (hupper : ∀ i, range (D.inclusion ∘ D.upper i) = (fun s => F i (s, b i s)) '' Icc 0 1 ∪
      H Real.pi ⁻¹' ((fun s => F i (s, b i s)) '' Icc 0 1))
    (hlower : ∀ i, range (D.inclusion ∘ D.lower i) = (fun s => F i (s, a i s)) '' Icc 0 1 ∪
      H Real.pi '' ((fun s => F i (s, a i s)) '' Icc 0 1))
    (hz : D.inclusion D.basepoint ∈
      ({q | π q = -1} \ ⋃ i, range (L i)) \ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1) 1))
    (hzQ : D.inclusion D.basepoint ∈ Q) :
    HasFreePage D Q fun k => innerStrip (F (j k)) (σ k) := by
  have hS := D.isDiagram.complexStructure
  have hι := hS.isEmbedding
  have := connectedSpace_surface D
  obtain ⟨hcl, hcu, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨hcl', hcu'⟩ := isConnected_compl_circles D
  obtain ⟨hpage, hG⟩ := isPage_of_graphs hB hup hlow hH hF hr ha hb har hbr hupper hlower hz
  have hπ : ∀ x ∉ ⋃ i, range (L i), ContinuousAt π x := fun x hx => (hB.1 x hx).1.continuousAt
  have hr' : range D.inclusion =
      ((⋃ i, range (L i)) ∪ {q | π q = -1}) ∪ ((⋃ i, range (L i)) ∪ {q | π q = 1}) := by
    rw [hS.range_eq, hlow, hup, halfBook_inter fun q hq => (hB.1 q hq).2.1]
    ext x
    simp only [mem_ofPred_eq, mem_union]
    tauto
  have hpg := hQ.hasPage hj sdiff_subset (fun x hx => ⟨hQ.closure_subset hx, fun hx' => by
      obtain ⟨i, hi, p, hp, rfl⟩ := mem_iUnion₂.1 hx'
      exact hQ.notMem_closure i (fun h => hi (hj h)) p
        ⟨hp.1, (neg_le_neg hr.le).trans hp.2.1, by linarith [hp.2.2]⟩ hx⟩)
    (fun x hx => hr'.ge (Or.inl (Or.inr hx.1.1))) hpage hG hzQ
  have hcl0 := hpg.closure_preimage
  have hend : ∀ i, ∀ u ∈ Icc (-1 : ℝ) 1, F i (0, u) ∈ (⋃ j, range (L j)) ∧
      F i (1, u) ∈ ⋃ j, range (L j) := fun i u hu => by
    obtain ⟨-, -, -, ⟨l, φ, -, hl⟩, m, ψ, -, hm⟩ := hF.1 i
    refine ⟨mem_iUnion.2 ⟨m, ψ (-u), ?_⟩, mem_iUnion.2 ⟨l, φ u, (hl u hu).symm⟩⟩
    simpa using (hm (-u) ⟨neg_le_neg hu.2, neg_le.2 hu.1⟩).symm
  have hQc : ∀ k, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, p.1 ∈ Icc (σ k 0) (σ k 1) →
      F (j k) p ∈ closure Q := by
    intro k p hp hp1
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have hlt := (hQ.isStripChange k).strictMonoOn h01.1 h01.2 one_pos
    have hsub : Icc (σ k 0) (σ k 1) ⊆ Icc 0 1 :=
      Icc_subset_Icc ((hQ.isStripChange k).mapsTo h01.1).1 ((hQ.isStripChange k).mapsTo h01.2).2
    have h1 : ContinuousOn (fun s => F (j k) (s, p.2)) (Icc (σ k 0) (σ k 1)) :=
      (hF.1 (j k)).1.comp (by fun_prop) fun s hs => ⟨hsub hs, hp.2⟩
    have h2 := (h1 p.1 hp1).mono Ioo_subset_Icc_self |>.mem_closure_image (by
      rwa [closure_Ioo hlt.ne])
    refine closure_mono (image_subset_iff.2 fun s hs => ?_) h2
    exact (hQ.mem_iff k (s, p.2) ⟨hsub (Ioo_subset_Icc_self hs), hp.2⟩).2 hs
  -- one kind of circles
  have key : ∀ (K : M ≃ₜ M), (∀ q ∈ ⋃ i, range (L i), K q = q) →
      (∀ q ∉ ⋃ i, range (L i), π (K q) = -π q) → ∀ (c : Fin (D.genus + 1 - 1) → Circle → D.Surface),
      CurveFamily.IsCurveFamily c → IsConnected (⋃ i, range (c i))ᶜ →
      ∀ g : Fin (D.genus + 1 - 1) → ℝ → ℝ, (∀ i, Continuous (g i)) →
      (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, g i s ∈ Icc (-1 : ℝ) 1) → (∀ i, range (D.inclusion ∘ c i) =
        (fun s => F i (s, g i s)) '' Icc 0 1 ∪ K '' ((fun s => F i (s, g i s)) '' Icc 0 1)) →
      IsPreconnected (closure (D.inclusion ⁻¹' Q) ∪ ⋃ i, range (c i))ᶜ ∧
        ∀ i, ¬range (c i) ⊆ closure (D.inclusion ⁻¹' Q) := by
    intro K hK hK' c hc hcc g hg hg1 hcK
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    rw [hcl0]
    refine ⟨isPreconnected_compl_of_fold (isDoubling_of_turn hπ hK hK') hι hr' hc hcc
      (f := fun i s => F i (s, g i s)) (fun i => ?_) (fun i => ?_) (fun i => Or.inl (hend i _ ?_).1)
      (fun i => Or.inl (hend i _ ?_).2) (fun i => ?_) hcK isClosed_closure (fun x hx => ?_)
      (fun x hx => ?_) fun i s hs hsC => ?_, fun i hi => ?_⟩
    · exact (hF.1 i).1.comp (continuous_id.prodMk (hg i)).continuousOn fun s hs => ⟨hs, hg1 i s hs⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact (strip_mem hF i (w := ⟨s, g i s⟩) ⟨hs, hg1 i s hs⟩).symm
    · exact hg1 i 0 h0
    · exact hg1 i 1 h1
    · have h2 := (hF.1 i).2.2.1 (mem_image_of_mem _ (show ((1 / 2 : ℝ), g i (1 / 2)) ∈
        Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 from ⟨by norm_num, hg1 i _ (by norm_num)⟩))
      rintro (h3 | h3)
      · exact h2.2 h3
      · have h4 : π (F i (1 / 2, g i (1 / 2))) = -1 := h2.1
        rw [show π (F i (1 / 2, g i (1 / 2))) = 1 from h3] at h4
        norm_num [Complex.ext_iff] at h4
    · obtain ⟨h2, h3⟩ := hQ.closure_subset hx
      refine ⟨Or.inr h2, fun h4 => ?_⟩
      have h5 : π x = -1 := h2
      rw [show π x = 1 from h4.resolve_left h3] at h5
      norm_num [Complex.ext_iff] at h5
    · by_cases hxB : x ∈ ⋃ i, range (L i)
      · exact ⟨{x}, singleton_subset_iff.2 hx, isPreconnected_singleton, rfl, x, rfl, Or.inl hxB⟩
      · obtain ⟨T, hT, hTc, hxT, y, hyT, hy⟩ :=
          hQ.exists_isPreconnected x ⟨hx.1.resolve_left hxB, hx.2⟩
        exact ⟨T, hT, hTc, hxT, y, hyT, Or.inl hy⟩
    · by_cases hij : i ∈ range j
      · obtain ⟨k, rfl⟩ := hij
        have h2 : s ∉ Icc (σ k 0) (σ k 1) := fun h => hsC (hQc k (s, g (j k) s) ⟨hs, hg1 _ s hs⟩ h)
        have h3 : ∀ t ∈ Icc (0 : ℝ) 1, F (j k) (t, g (j k) t) ∈ closure Q →
            t ∈ Icc (σ k 0) (σ k 1) :=
          fun t ht h => hQ.mem_of_mem_closure k (t, g (j k) t) ⟨ht, hg1 _ t ht⟩ h
        rcases lt_or_ge s (σ k 0) with h4 | h4
        · exact Or.inl fun t ht h => (h3 t ⟨ht.1, ht.2.trans hs.2⟩ h).1.not_gt (ht.2.trans_lt h4)
        · have h5 : σ k 1 < s := not_le.1 fun h => h2 ⟨h4, h⟩
          exact Or.inr fun t ht h => (h3 t ⟨hs.1.trans ht.1, ht.2⟩ h).2.not_gt (h5.trans_le ht.1)
      · exact Or.inl fun t ht => hQ.notMem_closure i hij (t, g i t)
          ⟨⟨ht.1, ht.2.trans hs.2⟩, hg1 i t ⟨ht.1, ht.2.trans hs.2⟩⟩
    · obtain ⟨u, hu⟩ := (hcK i).ge (Or.inl (mem_image_of_mem _ h0))
      have h2 := hi (mem_range_self u)
      rw [mem_preimage, show D.inclusion (c i u) = F i (0, g i 0) from hu] at h2
      exact (hQ.closure_subset h2).2 (hend i _ (hg1 i 0 h0)).1
  have hturn : ∀ q ∉ ⋃ i, range (L i), π (H Real.pi q) = -π q := fun q hq => by
    rw [hH.2.2.2 _ q hq, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul]
  obtain ⟨hl1, hl2⟩ := key (H Real.pi) (hH.2.2.1 _) hturn D.lower hcl hcl' a hac (fun i s hs => by
    by_cases hi : i ∈ J
    · rw [ha i hi]
      constructor <;> linarith [hs.1, hs.2]
    · exact abs_le.1 ((har i hi s).trans hr.le)) hlower
  obtain ⟨hu1, hu2⟩ := key (H Real.pi).symm (fun q hq => by
      rw [Homeomorph.symm_apply_eq, hH.2.2.1 _ q hq]) (fun q hq => by
      have h1 : (H Real.pi).symm q ∉ ⋃ i, range (L i) := fun h => hq (by
        have := hH.2.2.1 Real.pi _ h
        rw [Homeomorph.apply_symm_apply] at this
        exact this ▸ h)
      have h2 := hturn _ h1
      rw [Homeomorph.apply_symm_apply] at h2
      rw [h2, neg_neg]) D.upper hcu hcu' b hbc (fun i s _ => by
      by_cases hi : i ∈ J
      · rw [hb i hi]
        norm_num
      · exact abs_le.1 ((hbr i hi s).trans hr.le)) fun i => by
      rw [hupper i, (H Real.pi).image_symm]
  refine ⟨hpg, hl1, hu1, hl2, hu2, ?_⟩
  -- the region of the basepoint leaves the inner page
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have : LocallyPathConnectedSpace D.Surface := ChartedSpace.locallyPathConnectedSpace ℂ D.Surface
  set U := ((⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i))ᶜ with hUdef
  have hU : IsOpen U := ((isClosed_iUnion_of_finite hcl.isClosed_range).union
    (isClosed_iUnion_of_finite hcu.isClosed_range)).isOpen_compl
  have hzU : D.basepoint ∈ U := fun h => (D.isDiagram.isPointed.basepoint_mem 0).2 <| h.imp
    (fun h => by
      obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i, u, congrArg D.inclusion hu⟩) fun h => by
      obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i, u, congrArg D.inclusion hu⟩
  obtain ⟨y, hy, hyQ⟩ : ∃ y ∈ connectedComponentIn U D.basepoint,
      y ∉ closure (D.inclusion ⁻¹' Q) := by
    rw [hcl0]
    rcases isEmpty_or_nonempty (Fin (D.genus + 1 - 1)) with he | hne
    · have h1 : π (H Real.pi (D.inclusion D.basepoint)) = 1 := by
        rw [hturn _ hz.1.2, show π (D.inclusion D.basepoint) = -1 from hz.1.1, neg_neg]
      obtain ⟨y, hy⟩ := hr'.ge (Or.inr (Or.inr h1))
      refine ⟨y, ?_, fun h => ?_⟩
      · rw [hUdef, iUnion_of_empty, iUnion_of_empty, union_empty, compl_empty,
          connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
        trivial
      · have h2 : π (D.inclusion y) = -1 := (hQ.closure_subset h).1
        rw [hy, h1] at h2
        norm_num [Complex.ext_iff] at h2
    · obtain ⟨i, hi⟩ := hJ hne
      have h2 : ContinuousOn (fun s : ℝ => F i (s, 1 / 2)) (Icc 0 1) :=
        (hF.1 i).1.comp (by fun_prop) fun s hs => ⟨hs, by norm_num⟩
      have h3 := (h2 0 (by simp)).mono (Ioo_subset_Icc_self.trans
        (Icc_subset_Icc_right (show (1 / 2 : ℝ) ≤ 1 by norm_num)))
      have h4 : F i (0, 1 / 2) ∉ closure Q := fun h =>
        (hQ.closure_subset h).2 (hend i (1 / 2) (by norm_num)).1
      have : (𝓝[Ioo 0 (1 / 2)] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot (by norm_num)
      obtain ⟨s, hs, hs'⟩ := ((h3.eventually_mem
        (isClosed_closure.isOpen_compl.mem_nhds h4)).and self_mem_nhdsWithin).exists
      have hw : (⟨s, 1 / 2⟩ : ℂ) ∈ wideSectors :=
        ⟨⟨⟨hs'.1.le, by simp only; exact hs'.2.le.trans (by norm_num)⟩, by norm_num⟩,
          ⟨hs'.1, by simp only; exact hs'.2.trans_le (by norm_num)⟩,
          Or.inl ⟨by norm_num, by simp only; linarith [hs'.2]⟩⟩
      have hcomp := hpage.apply_eq (f := connectedComponentIn U)
        (fun x _ y hy => (connectedComponentIn_eq hy).symm) hi hw
      refine ⟨stripMap D.inclusion (F i) ⟨s, 1 / 2⟩, ?_, fun h => ?_⟩
      · rw [← hcomp]
        refine mem_connectedComponentIn (by_contra fun h => ?_)
        have h5 := mem_connectedComponentIn hzU
        rw [← hcomp, connectedComponentIn_eq_empty h] at h5
        exact h5
      · rw [mem_preimage, hG i _ hw.1] at h
        exact hs h
  have hpath : IsPathConnected (connectedComponentIn U D.basepoint) :=
    hU.connectedComponentIn.isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 hzU)
  exact exists_joinedIn_of_notMem isClosed_closure
    ((hpath.joinedIn _ (mem_connectedComponentIn hzU) _ hy).mono (connectedComponentIn_subset _ _))
    (subset_closure hzQ) hyQ

/-- **Inner pages are free.**  An inner page of the page of a contact diagram that contains the
basepoint is a free page of the diagram. -/
theorem hasFreePage {D : AnalyticDiagram (-o)} {j : κ → Fin (D.genus + 1 - 1)}
    {F : Fin (D.genus + 1 - 1) → ℝ × ℝ → M} (hQ : IsInnerPage L π F j σ Q)
    (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L π)
    (hup : D.upperBody = {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (π q).im})
    (hlow : D.lowerBody = {q | q ∈ ⋃ i, range (L i) ∨ (π q).im ≤ 0})
    {H : ℝ → M ≃ₜ M} (hH : IsPageTurn L π H)
    (hF : IsArcBasis L ({q | π q = -1} \ ⋃ i, range (L i)) F)
    (hupper : ∀ i, range (D.inclusion ∘ D.upper i) = arc (F i) ∪ H Real.pi ⁻¹' arc (F i))
    (hlower : ∀ i, range (D.inclusion ∘ D.lower i) = push (F i) ∪ H Real.pi '' push (F i))
    (hz : D.inclusion D.basepoint ∈
      ({q | π q = -1} \ ⋃ i, range (L i)) \ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1) 1))
    (hzQ : D.inclusion D.basepoint ∈ Q) :
    HasFreePage D Q fun k => innerStrip (F (j k)) (σ k) :=
  hQ.hasFreePage_of_graphs hB hup hlow hH hF (J := univ) (subset_univ _)
    (fun ⟨i⟩ => ⟨i, mem_univ i⟩) zero_lt_one (a := fun _ s => 2 * s - 1) (b := fun _ _ => 0)
    (fun _ => by fun_prop) (fun _ => continuous_const) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun i hi => absurd (mem_univ i) hi) (fun i hi => absurd (mem_univ i) hi) hupper hlower hz hzQ

end IsInnerPage

end FurtherProofs.ContactClass
