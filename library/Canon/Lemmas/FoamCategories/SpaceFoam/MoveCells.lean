/-
The moves of pictures of seams are relations between foams.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Passing
import Canon.Lemmas.FoamCategories.SpaceFoam.PictureCell

/-!
# The moves of pictures of seams as relations between foams

* `FoamCat.SpaceFoam.foamEq_exchange`: nodes side by side exchange their heights.
* `FoamCat.SpaceFoam.foamEq_zigzagLeft`, `FoamCat.SpaceFoam.foamEq_zigzagRight`: the zigzags.
* `FoamCat.SpaceFoam.foamEq_turnCap`, `FoamCat.SpaceFoam.foamEq_turnCup`: a crossing turns.
* `FoamCat.SpaceFoam.foamEq_bigon`: two crossings of free seams cancel.
* `FoamCat.SpaceFoam.foamEq_slideDot`: a dot passes a seam.
-/

universe u

open PresentedBicategory
open scoped symmDiff

namespace FoamCat.SpaceFoam

variable {N n : ℕ} {O S : Finset ℕ} {k : Type u} [CommRing k]

/-- A layer beside strands. -/
theorem layerCell_beside (u u' v v' : List ℕ) (g : Node) :
    layerCell k N O (u ++ u', g, v' ++ v) =
      whisk k (web N (openAt (openAt O v) (u' ++ g.dom ++ v')) u) (web N O v)
        (layerCell k N (openAt O v) (u', g, v')) := by
  simp [layerCell, whisk_whisk, web_append, openAt_append]

/-- A picture beside strands. -/
theorem pictureCell_beside {x y : List ℕ} {D : List Layer} (h : IsPath x D y) (u v : List ℕ) :
    pictureCell k N O (beside u D v) =
      whisk k (web N (openAt (openAt O v) x) u) (web N O v) (pictureCell k N (openAt O v) D) := by
  induction D generalizing x with
  | nil => simp [pictureCell]
  | cons l D ih =>
    obtain ⟨u', g, v'⟩ := l
    obtain ⟨rfl, h⟩ := h
    have e := ih h
    simp only [pictureCell, beside_cons, List.map_cons, List.prod_cons, map_mul,
      layerCell_beside] at e ⊢
    rw [e]
    simp [openAt_append, openAt_dom]

/-- Two nodes side by side exchange their heights. -/
theorem foamEq_exchange (q : List ℕ) (g h : Node)
    (hg : IsLayer N n S ([], g, q ++ h.dom)) (hh : IsLayer N n S (g.cod ++ q, h, [])) :
    FoamEq k n (region 0 N S) (web N S (g.dom ++ q ++ h.dom)) (web N S (g.cod ++ q ++ h.cod))
      (pictureCell k N S [([], g, q ++ h.dom), (g.cod ++ q, h, [])])
      (pictureCell k N S [(g.dom ++ q, h, []), ([], g, q ++ h.cod)]) := by
  obtain ⟨h₁, h₂, h₃⟩ := hg
  obtain ⟨h₄, h₅, h₆⟩ := hh
  simp only [List.nil_append, List.append_nil, List.append_assoc, isLevel_append, openAt_nil]
    at h₁ h₂ h₃ h₄ h₅ h₆
  have hm := nodeCell_mem (k := k) h₁.2.2 h₅.2.2 h₆
  rw [openAt_append] at h₃
  have hp := whisk_mem (o := region 0 N (openAt S h.dom)) (X := web N (openAt S h.dom) (g.dom ++ q))
    (Y := web N (openAt S h.dom) (g.cod ++ q)) [] (web N (openAt S h.dom) q)
    (nodeCell_mem (k := k) (by simpa [openAt_append] using h₁.1)
      (by simpa [openAt_append] using h₂.1) h₃) (wordAct_web h₁.2.1) (by simp [web_append])
    (by simp [web_append])
  have e := FoamEq.exchange hm (wordAct_web h₁.2.2) hp
  simpa [pictureCell, layerCell, web_append, openAt_append, openAt_dom, whisk_whisk] using e

/-- Equal foams of pictures stay equal beside strands. -/
theorem foamEq_beside {x y : List ℕ} {A B : List Layer} (hA : IsPath x A y) (hB : IsPath x B y)
    (u : List ℕ) {v : List ℕ} (hv : IsLevel N n O v)
    (h : FoamEq k n (region 0 N (openAt O v)) (web N (openAt O v) x) (web N (openAt O v) y)
      (pictureCell k N (openAt O v) A) (pictureCell k N (openAt O v) B)) :
    FoamEq k n (region 0 N O) (web N O (u ++ x ++ v)) (web N O (u ++ y ++ v))
      (pictureCell k N O (beside u A v)) (pictureCell k N O (beside u B v)) := by
  rw [pictureCell_beside hA, pictureCell_beside hB]
  refine h.whisk _ _ (wordAct_web hv) ?_ ?_
  · simp [web_append, openAt_append]
  · simp [web_append, openAt_append, hA.openAt_eq]

/-- A zigzag of a seam is straight. -/
theorem foamEq_zigzagLeft {c : ℕ} (h : IsLevel N n S [c]) :
    FoamEq k n (region 0 N S) (web N S [c]) (web N S [c])
      (pictureCell k N S [([], .cup c, [c]), ([c], .cap c, [])]) 1 := by
  obtain ⟨hc, h₁, h₂⟩ := h
  have h₃ : IsThin N n (S ∆ {c} ∆ {c}) := by rwa [toggle_toggle]
  have := (isWebAdjoint_seam (k := k) (S := S ∆ {c}) hc.1 hc.2
    (IsThin.cut_le h₁ h₃ hc)).zigzag_right
  rw [toggle_toggle] at this
  simpa [pictureCell, layerCell, nodeCell, Node.dom, toggle_toggle] using this

/-- A zigzag of a seam is straight. -/
theorem foamEq_zigzagRight {c : ℕ} (h : IsLevel N n S [c]) :
    FoamEq k n (region 0 N S) (web N S [c]) (web N S [c])
      (pictureCell k N S [([c], .cup c, []), ([], .cap c, [c])]) 1 := by
  obtain ⟨hc, h₁, h₂⟩ := h
  have := (isWebAdjoint_seam (k := k) (S := S) hc.1 hc.2 (h₂.isThin.cut_le h₁ hc)).zigzag_left
  simpa [pictureCell, layerCell, nodeCell, Node.dom] using this

/-- A crossing turns over a maximum. -/
theorem foamEq_turnCap {c d : ℕ} (h : IsLayer N n S ([], .cross d c, [])) :
    FoamEq k n (region 0 N S) (web N S [c, d, c]) (web N S [d])
      (pictureCell k N S [([], .cross c d, [c]), ([d], .cap c, [])])
      (pictureCell k N S [([c], .cross d c, []), ([], .cap c, [d])]) := by
  obtain ⟨hd, hc, hdc, hT⟩ := isLayer_cross.1 h
  rw [Finset.pair_comm] at hT
  have e := (isSquareMate_crossingCell (k := k) (S := S) le_rfl hc hd hdc.symm hT).symm
  simpa [pictureCell, layerCell, nodeCell, Node.dom, toggle_toggle] using e

/-- A crossing turns over a minimum. -/
theorem foamEq_turnCup {c d : ℕ} (h : IsLayer N n S ([], .cross c d, [])) :
    FoamEq k n (region 0 N S) (web N S [d]) (web N S [c, d, c])
      (pictureCell k N S [([], .cup c, [d]), ([c], .cross c d, [])])
      (pictureCell k N S [([d], .cup c, []), ([], .cross d c, [c])]) := by
  obtain ⟨hc, hd, hcd, hT⟩ := isLayer_cross.1 h
  have h₀ : IsThin N n S := hT.mono (by grind)
  have h₁ : IsThin N n (S ∆ {c}) := hT.mono (by grind [Finset.mem_symmDiff])
  have h₂ : IsThin N n (S ∆ {d}) := hT.mono (by grind [Finset.mem_symmDiff])
  have h₃ : IsThin N n (S ∆ {c} ∆ {d}) := hT.mono (by grind [Finset.mem_symmDiff])
  have hT' : IsThin N n (S ∆ {c} \ {c, d}) := hT.mono (by grind [Finset.mem_symmDiff])
  have e := isSquareMate_crossingCell (k := k) (S := S ∆ {c}) le_rfl hc hd hcd hT'
  have a₁ := isWebAdjoint_seam (k := k) (S := S) hc.1 hc.2 (h₀.cut_le h₁ hc)
  have a₂ := isWebAdjoint_seam (k := k) (S := S ∆ {d}) hc.1 hc.2
    (h₂.cut_le (by rwa [toggle_comm]) hc)
  have m₁ := crossingCell_mem (k := k) (S := S) le_rfl hc hd hcd hT
  have m₂ := crossingCell_mem (k := k) (S := S ∆ {c}) le_rfl hd hc hcd.symm
    (by rwa [Finset.pair_comm])
  have w₁ := wordAct_web (N := N) (O := S) (w := [d]) ⟨hd, h₂, h₀⟩
  have w₂ := wordAct_web (N := N) (O := S ∆ {c}) (w := [d]) ⟨hd, h₃, h₁⟩
  simp only [toggle_toggle, toggle_comm S c d, web_cons, web_nil, List.append_nil, openAt_nil,
    openAt_cons] at e m₁ m₂ a₁ a₂ w₁ w₂
  have f := FoamEq.symm (e.units a₁ a₂ w₁ w₂ m₁ m₂)
  simpa [pictureCell, layerCell, nodeCell, Node.dom, toggle_toggle, toggle_comm S c d] using f

/-- Two crossings of seams separated by an open cut cancel. -/
theorem foamEq_bigon {c d m : ℕ} (h : IsLayer N n S ([], .cross c d, [])) (hm : m ∈ S)
    (hcm : c < m ∧ m < d ∨ d < m ∧ m < c) :
    FoamEq k n (region 0 N S) (web N S [c, d]) (web N S [c, d])
      (pictureCell k N S [([], .cross c d, []), ([], .cross d c, [])]) 1 := by
  obtain ⟨hc, hd, hcd, hT⟩ := isLayer_cross.1 h
  have e := crossingCell_mul_crossingCell (k := k) (S := S) le_rfl hc hd hcd hT hm hcm
  simpa [pictureCell, layerCell, nodeCell, Node.dom] using e

/-- A dot passes a seam that does not bound its facet. -/
theorem foamEq_slideDot {a b c : ℕ} (j : ℕ) (h : IsLevel N n S [c])
    (hd : (Node.dot b a j).Fits N S) (hcb : c < b ∨ b + a < c) :
    FoamEq k n (region 0 N S) (web N S [c]) (web N S [c])
      (pictureCell k N S [([c], .dot b a j, [])]) (pictureCell k N S [([], .dot b a j, [c])]) := by
  obtain ⟨hc, h₁, h₂⟩ := h
  obtain ⟨hj, hba, hb, ha, hS⟩ := hd
  have hle := h₂.cut_le h₁ hc
  have hfac := facets_dot (by omega) hba hb ha hS
  have hd₀ : 0 ∉ (FoamPiece.dot a ⟨j, hj⟩).labels := by
    simp only [FoamPiece.labels, List.mem_singleton]
    omega
  have hz : ∀ (T : Finset ℕ) (x y : ℕ), eraseZeros (facets T x y) = facets T x y :=
    fun _ _ _ => eraseZeros_facets
  rcases hcb with hcb | hcb
  · have hbS : b ∈ S := hb.resolve_left (by omega)
    obtain ⟨-, hr⟩ := right_of_open (j := N) (by omega) hbS hcb
    have hf := seamVertex_fits (n := n) (i := 0) (j := b) (S := S) hc.1 hcb (hr ▸ hle)
    have e := dot_slide_left (k := k) (n := n) (beforeCut 0 S c) (seamVertex 0 b S c)
      (afterCut b S c) a ⟨j, hj⟩ (facets S (b + a) N) ((Vertex.fits_iff _).1 hf)
    have hR : facets (S ∆ {c}) (b + a) N = facets S (b + a) N :=
      facets_congr fun x hx _ => mem_toggle_iff (by omega)
    rw [← facets_eq_input hc.1 hcb, ← facets_toggle_eq_output hc.1 hcb, ← hfac,
      ← seamWord_eq hc.1 hcb, seamWord_right (j := N) (by omega) hbS hcb] at e
    simpa [pictureCell, layerCell, nodeCell, Node.dom, hj, pieceCell, hd₀, hz, hR, whisk_ι,
      region] using e
  · have hbS : b + a ∈ S := ha.resolve_left (by omega)
    obtain ⟨-, hr⟩ := left_of_open (i := 0) (by omega) hbS hcb
    have hf := seamVertex_fits (n := n) (i := b + a) (j := N) (S := S) hcb hc.2 (hr ▸ hle)
    have e := dot_slide_right (k := k) (n := n) (facets S 0 b) a ⟨j, hj⟩ (beforeCut (b + a) S c)
      (seamVertex (b + a) N S c) (afterCut N S c) ((Vertex.fits_iff _).1 hf)
    have hL : facets (S ∆ {c}) 0 b = facets S 0 b :=
      facets_congr fun x _ hx => mem_toggle_iff (by omega)
    have hw : seamWord 0 N S c = [(seamVertex (b + a) N S c).step
        (facets S 0 b ++ [a] ++ beforeCut (b + a) S c).length] := by
      have h₃ := facets_dot (N := b + a) (by omega) le_rfl hb (.inl rfl) hS
      obtain ⟨h₄, h₅⟩ := left_of_open (i := 0) (by omega) hbS hcb
      rw [facets_self, List.append_nil] at h₃
      rw [seamWord_eq hc.1 hc.2, h₄, h₃]
      simp only [seamVertex, h₅]
    have h₆ := facets_eq_input (S := S) hcb hc.2
    have h₇ := facets_toggle_eq_output (S := S) hcb hc.2
    rw [← hw, List.append_assoc _ _ (afterCut N S c), List.append_assoc _ (beforeCut (b + a) S c),
      ← List.append_assoc (beforeCut (b + a) S c), ← h₆, ← h₇, ← hfac] at e
    simpa [pictureCell, layerCell, nodeCell, Node.dom, hj, pieceCell, hd₀, hz, hL, whisk_ι,
      region] using e

end FoamCat.SpaceFoam
