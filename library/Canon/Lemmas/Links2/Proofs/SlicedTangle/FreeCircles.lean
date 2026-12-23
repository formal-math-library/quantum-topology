import Canon.Bridge.Proofs.Diagram.DiagramWord
import Canon.Lemmas.Links2.Proofs.Diagram.SlicedSlices
import Canon.Lemmas.Links2.Proofs.SlicedTangle.PointColours
import Canon.Other.Proofs.Lemmas.Knot.Tangle.LabelledNumbering
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Numbering

/-!
# Free circles of sliced diagrams

The proofs count the free circles of a closed diagram while they read its slices: each maximum that
joins the two ends of one strand without crossings closes one. The official code follows the
strands of the rows and counts the components that meet no crossing. Both numbers agree. If every
free circle has a colour of its own, then so have the components without crossings, and conversely.

## Main results

* `Published2.Links.SlicedTangle.numFreeCircles_eq`: the number of free circles is the number of
  components without crossings.
-/

namespace Published2.Links.SlicedTangle

open Canon (TangleEnd)
open Canon.SlicedTangle (Generator Slice NoCoupon IsPath recolour)
open Diagram (Elementary simpleEnds IsSliced)
open Diagram.Sliced
open FoamCat
open BorderedKnot.StateSum (Reaches)
open SlicedSlices

universe u

variable {κ : Type u} {W : List (List Elementary)} {c : ℕ × ℕ → TangleEnd κ} {z z' : ℕ × Bool × ℕ}

/-- Every piece of a word is read. -/
theorem mem_wordPieces_of_mem {P : Piece} (hP : P.Mem W) : P ∈ wordPieces 0 W := by
  simpa using mem_wordPieces_of_getElem? (j := 0) hP

/-- A strand has one colour at the two ends of a piece. -/
theorem colour_exit (hc : ∀ P ∈ wordPieces 0 W, P.Oriented c) (hz : IsEnd W z) :
    (c (endPoint (exit W z))).1 = (c (endPoint z)).1 := by
  obtain ⟨P, side, loc, hP, hl, rfl⟩ := hz.exists_piece_endOf
  have h := hc P (mem_wordPieces_of_mem hP)
  rw [hP.exit_endOf hl, endPoint_endOf, endPoint_endOf]
  obtain ⟨j, l, e, r⟩ := P
  cases e <;> cases side <;> rcases loc with _ | _ | loc <;>
    simp [Elementary.ends, Elementary.through, Piece.pointOf, Piece.Oriented] at hl h ⊢ <;>
    simp [h, TangleEnd.flip]

/-- The point of an end, seen from the neighbouring row. -/
theorem endPoint_cross (hw : IsSliced W 0 0) (hz : IsEnd W z) :
    endPoint (cross z) = endPoint z := by
  have := hz.isOuter hw
  obtain ⟨j, side, a⟩ := z
  cases side <;> simp [endPoint, Diagram.Sliced.cross, isOuter] at this ⊢
  omega

theorem endPoint_dirEnd (hw : IsSliced W 0 0) (hz : IsEnd W z) (e : Bool) :
    endPoint (dirEnd e z) = endPoint z := by
  cases e
  · rfl
  · exact endPoint_cross hw hz

/-- A strand has one colour. -/
theorem colour_leads (hw : IsSliced W 0 0) (hc : ∀ P ∈ wordPieces 0 W, P.Oriented c)
    (hz : IsEnd W z) (h : Leads W z z') : (c (endPoint z')).1 = (c (endPoint z)).1 := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk := hz.iterate_next hw k
    rw [Function.iterate_succ_apply', next, endPoint_cross hw hk.exit, colour_exit hc hk, ih]

/-- The points on the lines of a piece are points of ends. -/
theorem exists_isEnd {P : Piece} (hP : P.Mem W) {x : ℕ × ℕ} (hx : x ∈ P.below ++ P.above) :
    ∃ z, IsEnd W z ∧ endPoint z = x := by
  have hrow : layer W P.row = P.left ++ P.kind :: P.right := by
    rw [layer, List.getD_eq_getElem?_getD, hP]
    rfl
  have hsum : ∀ side, simpleEnds (layer W P.row) side =
      simpleEnds P.left side + P.kind.ends side + simpleEnds P.right side := fun side => by
    simp [hrow, simpleEnds, Nat.add_assoc]
  have hs : simpleEnds (P.left ++ [P.kind]) true = simpleEnds P.left true + P.kind.ends true := by
    simp [simpleEnds]
  simp only [Piece.below, Piece.above, Piece.leftPoints, Piece.rightPoints, Piece.lowerPoint,
    Piece.upperPoint, List.mem_append, List.mem_map, List.mem_range, hs] at hx
  rcases hx with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) |
    (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
  · exact ⟨(P.row, false, q), by simp only [IsEnd, hsum]; omega, rfl⟩
  · exact ⟨(P.row, false, simpleEnds P.left false + q), by simp only [IsEnd, hsum]; omega, rfl⟩
  · exact ⟨(P.row, true, simpleEnds P.left true + P.kind.ends true + q), by
      simp only [IsEnd, hsum]; omega, rfl⟩
  · exact ⟨(P.row, false, q), by simp only [IsEnd, hsum]; omega, rfl⟩
  · exact ⟨(P.row, true, simpleEnds P.left true + q), by simp only [IsEnd, hsum]; omega, rfl⟩
  · exact ⟨(P.row, true, simpleEnds P.left true + P.kind.ends true + q), by
      simp only [IsEnd, hsum]; omega, rfl⟩

/-- The ends of a slice of a word have the colours of points. -/
theorem exists_isEnd_of_mem (hc : ∀ P ∈ wordPieces 0 W, P.Oriented c) {x : Slice κ (NoCoupon κ)}
    (hx : x ∈ toSlices c (wordPieces 0 W)) {a : TangleEnd κ} (ha : a ∈ x.src ++ x.tgt) :
    ∃ z, IsEnd W z ∧ c (endPoint z) = a := by
  obtain ⟨P, hP, hx⟩ := List.mem_flatMap.1 hx
  have h := P.isPath_slices (hc P hP)
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
  rw [Piece.slices, Option.mem_toList.1 hg] at h
  obtain ⟨h₁, h₂⟩ := h
  rw [h₁, show _ = P.above.map c from h₂, ← List.map_append] at ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
  obtain ⟨z, hz, rfl⟩ := exists_isEnd (mem_of_mem_wordPieces hP) hy
  exact ⟨z, hz, rfl⟩

/-- The colours at the crossings of the slices of a word are those of the ends of its crossings. -/
theorem exists_crossingLabels_iff (hc : ∀ P ∈ wordPieces 0 W, P.Oriented c) {k : κ} :
    (∃ p ∈ (toSlices c (wordPieces 0 W)).filterMap Slice.crossingLabels, p.1 = k ∨ p.2 = k) ↔
      ∃ z, IsEnd W z ∧ isCrossEnd W z = true ∧ (c (endPoint z)).1 = k := by
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨x, hx, hxp⟩ := List.mem_filterMap.1 hp
    obtain ⟨P, hP, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    have hP := mem_of_mem_wordPieces hP
    have hg := Option.mem_toList.1 hg
    obtain ⟨hk, i, hi, rfl⟩ : P.kind.isCross = true ∧ ∃ i < 2, (c (P.lowerPoint i)).1 = k := by
      rcases hk : P.kind with _ | _ | _ | _ | _ <;> simp [Piece.gen, hk] at hg <;> subst hg <;>
        simp [Slice.crossingLabels] at hxp <;> subst hxp
      · exact ⟨rfl, h.elim (fun h => ⟨0, by omega, h⟩) fun h => ⟨1, by omega, h⟩⟩
      · exact ⟨rfl, h.elim (fun h => ⟨1, by omega, h⟩) fun h => ⟨0, by omega, h⟩⟩
    have hl : i < P.kind.ends false := by
      revert hk
      cases P.kind <;> simp [Elementary.isCross, Elementary.ends, hi]
    exact ⟨P.endOf false i, hP.isEnd hl, (hP.isCrossEnd_endOf hl).trans hk, rfl⟩
  · rintro ⟨z, hz, hzc, rfl⟩
    obtain ⟨P, side, loc, hP, hl, rfl⟩ := hz.exists_piece_endOf
    have h := hc P (mem_wordPieces_of_mem hP)
    rw [hP.isCrossEnd_endOf hl] at hzc
    rw [endPoint_endOf]
    have key : ∀ {g p}, P.gen c = some g →
        Slice.crossingLabels (⟨P.leftPoints.map c, g, P.rightPoints.map c⟩ : Slice κ (NoCoupon κ)) =
          some p → p ∈ (toSlices c (wordPieces 0 W)).filterMap Slice.crossingLabels := fun hg hp =>
      List.mem_filterMap.2 ⟨_, List.mem_flatMap.2 ⟨P, mem_wordPieces_of_mem hP,
        List.mem_map.2 ⟨_, Option.mem_toList.2 hg, rfl⟩⟩, hp⟩
    rcases hk : P.kind with _ | _ | _ | _ | _ <;>
      simp [hk, Elementary.isCross, Elementary.ends, Piece.Oriented] at hzc hl h
    all_goals
      refine ⟨_, key (by rw [Piece.gen, hk]) rfl, ?_⟩
      obtain rfl | rfl : loc = 0 ∨ loc = 1 := by omega
      all_goals cases side <;> simp [Piece.pointOf, h]

/-- The colour of a maximum is one of its slice. -/
theorem exists_mem_of_isMaxEnd (hz : IsEnd W z) (hmax : isMaxEnd W z = true) :
    ∃ x ∈ toSlices c (wordPieces 0 W), ∃ a ∈ x.src ++ x.tgt, a.1 = (c (endPoint z)).1 := by
  obtain ⟨P, side, loc, hP, hl, rfl⟩ := hz.exists_piece_endOf
  have hk : P.kind = .max ∧ loc = 0 := by
    rw [isMaxEnd, hP.pieceAt_endOf hl] at hmax
    split at hmax
    · next h => exact (by simpa using h : _ ∧ _).2
    · simp at hmax
  have hs : side = false := by
    cases side
    · rfl
    · simp [hk.1, Elementary.ends] at hl
  refine ⟨⟨P.leftPoints.map c, .cap (c (P.lowerPoint 0)), P.rightPoints.map c⟩,
    List.mem_flatMap.2 ⟨P, mem_wordPieces_of_mem hP, ?_⟩, c (P.lowerPoint 0), ?_, ?_⟩
  · simp [Piece.slices, Piece.gen, hk.1]
  · simp [Slice.src, Generator.src]
  · rw [endPoint_endOf, hk.2, hs]
    rfl

/-- There are no more free circles than components without crossings. -/
theorem numFreeCircles_le (hw : IsSliced W 0 0) {d : Canon.SlicedTangle Unit (NoCoupon Unit) [] []}
    {dir : ℕ × ℕ → TangleEnd Unit} (hd : d.slices = toSlices dir (wordPieces 0 W)) :
    d.linkDiagram.numFreeCircles ≤ (freeLeaders W).length := by
  obtain ⟨d₁, hd₁, hlab, hocc⟩ := Canon.SlicedTangle.exists_redirect_eq d (fun _ => none) some
    (fun _ => rfl) (fun _ _ => rfl)
  rw [← Canon.SlicedTangle.colourStrands_eq_redirect] at hd₁
  have hL : ∀ j, linePoints j 0 = [] := fun j => rfl
  obtain ⟨c, -, hc, ho⟩ := exists_toSlices_eq (f := fun _ => ()) (dir := dir)
    (hL 0 ▸ hL _ ▸ isPieceChain_wordPieces W 0 0 0 hw) (pairwise_wordPieces W 0) d₁.isPath
    ((congrArg Canon.SlicedTangle.slices hd₁).trans hd) rfl
  have hnone : ∀ p ∈ d₁.crossingLabels, p = (none, none) := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    obtain ⟨-, e, -⟩ := hd₁ ▸ Canon.SlicedTangle.linkDiagram_colourStrands_isIso (fun _ => ()) d₁
    have hn := Fintype.card_congr e
    simp only [Fintype.card_fin] at hn
    have := hlab ⟨i, by rw [← hn, ← Canon.SlicedTangle.length_crossingLabels]; exact hi⟩
    rw [List.getElem?_eq_getElem hi] at this
    exact Option.some.inj this
  have hex : ∀ j, ∃ i : Fin (freeLeaders W).length,
      (c (endPoint (freeLeaders W)[i.1])).1 = some j := by
    intro j
    obtain ⟨x, hx, a, ha, haj⟩ := hocc j
    rw [← hc] at hx
    obtain ⟨z, hz, rfl⟩ := exists_isEnd_of_mem ho hx ha
    have hfree : ¬ Reaches W z := by
      rintro ⟨k, hk⟩
      obtain ⟨p, hp, h⟩ := (exists_crossingLabels_iff ho).2
        ⟨_, hz.iterate_next hw k, hk, (colour_leads hw ho hz ⟨k, rfl⟩).trans haj⟩
      rw [hc] at hp
      simp [hnone p hp] at h
    obtain ⟨i, e, hi⟩ := exists_freeLeader hw hz hfree
    exact ⟨i, by rw [← colour_leads hw ho (mem_freeLeaders hw (List.getElem_mem _)).1 hi,
      endPoint_dirEnd hw hz, haj]⟩
  choose i hi using hex
  simpa using Fintype.card_le_of_injective i fun j j' h =>
    Option.some.inj ((hi j).symm.trans (h ▸ hi j'))

/-- Directions that fit a piece, with colours that are constant along its strands. -/
theorem oriented_prod {P : Piece} {dir : ℕ × ℕ → TangleEnd Unit} {χ : ℕ × ℕ → κ}
    (h : P.Oriented dir) (hχ : P.Constant χ) : P.Oriented fun x => (χ x, (dir x).2) := by
  obtain ⟨j, l, e, r⟩ := P
  cases e <;> simp only [Piece.Oriented, Piece.Constant] at h hχ ⊢ <;> simp [h, hχ, TangleEnd.flip]

/-- New colours of the slices of a word are new colours of its points. -/
theorem recolour_toSlices {κ' : Type*} (f : κ → κ') (l : List Piece) :
    recolour f (toSlices c l) = toSlices (fun x => (f (c x).1, (c x).2)) l := by
  rw [recolour, toSlices, toSlices, List.map_flatMap]
  refine List.flatMap_congr fun P _ => ?_
  obtain ⟨j, l, e, r⟩ := P
  cases e <;> simp [Piece.slices, Piece.gen, Slice.colourStrands, Generator.colourStrands,
    Function.comp_def, Prod.map]

/-- The component without crossings on which an end lies. -/
noncomputable def freeComponent (W : List (List Elementary)) (z : ℕ × Bool × ℕ) :
    Option (Fin (freeLeaders W).length) :=
  open Classical in
  if h : ∃ i : Fin (freeLeaders W).length, ∃ e, Leads W (freeLeaders W)[i.1] (dirEnd e z) then
    some h.choose else none

theorem freeComponent_eq_some_iff (hw : IsSliced W 0 0) (hz : IsEnd W z)
    {i : Fin (freeLeaders W).length} :
    freeComponent W z = some i ↔ ∃ e, Leads W (freeLeaders W)[i.1] (dirEnd e z) := by
  rw [freeComponent]
  split_ifs with h
  · obtain ⟨e, he⟩ := h.choose_spec
    exact ⟨fun hi => ⟨e, Option.some.inj hi ▸ he⟩, fun ⟨e', he'⟩ =>
      congrArg some (freeLeader_unique hw hz he he').1⟩
  · exact ⟨fun hi => by simp at hi, fun hi => absurd ⟨i, hi⟩ h⟩

/-- The two directions at an end are those at the same end seen from the neighbouring row. -/
theorem freeComponent_cross (hw : IsSliced W 0 0) (hz : IsEnd W z) :
    freeComponent W (cross z) = freeComponent W z := by
  refine Option.ext fun i => ?_
  rw [freeComponent_eq_some_iff hw (hz.cross hw), freeComponent_eq_some_iff hw hz]
  constructor <;> rintro ⟨e, he⟩ <;> refine ⟨!e, ?_⟩ <;>
    cases e <;> simpa [dirEnd, hz.cross_cross hw] using he

/-- The two ends of a piece are on one component. -/
theorem freeComponent_exit (hw : IsSliced W 0 0) (hz : IsEnd W z) :
    freeComponent W (exit W z) = freeComponent W z := by
  have key : ∀ {z}, IsEnd W z → ∀ i, freeComponent W z = some i →
      freeComponent W (exit W z) = some i := fun {z} hz i h => by
    obtain ⟨e, he⟩ := (freeComponent_eq_some_iff hw hz).1 h
    refine (freeComponent_eq_some_iff hw hz.exit).2 ⟨!e, ?_⟩
    cases e
    · exact he.trans ⟨1, rfl⟩
    · exact he.trans ((leads_exit_cross hw hz).symm hw hz.exit)
  refine Option.ext fun i => ⟨fun h => ?_, key hz i⟩
  simpa [hz.exit_exit] using key hz.exit i h

/-- The component at a point of a word. -/
theorem freeComponent_endPoint (hw : IsSliced W 0 0) (hz : IsEnd W z) :
    freeComponent W ((endPoint z).1, true, (endPoint z).2) = freeComponent W z := by
  obtain ⟨j, side, a⟩ := z
  cases side
  · exact freeComponent_cross hw hz
  · rfl

/-- **The free circles are the components without crossings.** -/
theorem numFreeCircles_eq (hw : IsSliced W 0 0)
    {d : Canon.SlicedTangle Unit (NoCoupon Unit) [] []} {dir : ℕ × ℕ → TangleEnd Unit}
    (hdir : ∀ P ∈ wordPieces 0 W, P.Oriented dir) (hd : d.slices = toSlices dir (wordPieces 0 W)) :
    d.linkDiagram.numFreeCircles = (freeLeaders W).length := by
  refine (numFreeCircles_le hw hd).antisymm ?_
  let c : ℕ × ℕ → TangleEnd (Option (Fin (freeLeaders W).length)) := fun x =>
    (freeComponent W (x.1, true, x.2), (dir x).2)
  have hc : ∀ P ∈ wordPieces 0 W, P.Oriented c := fun P hP =>
    oriented_prod (hdir P hP) ((mem_of_mem_wordPieces hP).constant fun z hz => by
      rw [freeComponent_endPoint hw hz.exit, freeComponent_endPoint hw hz,
        freeComponent_exit hw hz])
  have hL : ∀ j, linePoints j 0 = [] := fun j => rfl
  let d₂ : Canon.SlicedTangle (Option (Fin (freeLeaders W).length)) (NoCoupon _) [] [] :=
    ⟨toSlices c (wordPieces 0 W), by
      simpa [hL] using isPath_toSlices (isPieceChain_wordPieces W 0 0 0 hw) hc⟩
  have hd₂ : (d₂.colourStrands fun _ => () : Canon.SlicedTangle Unit (NoCoupon Unit) [] []) = d :=
    Canon.SlicedTangle.ext ((recolour_toSlices _ _).trans hd.symm)
  rw [← hd₂, ← (Canon.SlicedTangle.linkDiagram_colourStrands_isIso (fun _ => ()) d₂).1]
  obtain ⟨col, hlab, hocc, -⟩ := d₂.exists_colouredValue
  have key : ∀ i : Fin (freeLeaders W).length, ∃ k, col.circleColour k = some i := by
    intro i
    obtain ⟨hz, hmax, hfree⟩ := mem_freeLeaders hw (List.getElem_mem i.2)
    have hi : (c (endPoint (freeLeaders W)[i.1])).1 = some i :=
      (freeComponent_endPoint hw hz).trans
        ((freeComponent_eq_some_iff hw hz).2 ⟨false, Leads.refl _⟩)
    obtain ⟨x, hx, a, ha, hai⟩ : ∃ x ∈ d₂.slices, ∃ a ∈ x.src ++ x.tgt, a.1 = some i := by
      rw [← hi]
      exact exists_mem_of_isMaxEnd hz hmax
    rcases hocc x hx a ha with ⟨y, hy⟩ | h
    · exfalso
      have hp := hlab y.1
      obtain ⟨z, hz', hzc, hzi⟩ := (exists_crossingLabels_iff hc (k := some i)).1
        ⟨_, List.mem_of_getElem? hp, by
          rw [← hai, ← hy]
          obtain ⟨k, s⟩ := y
          fin_cases s
          · exact .inr rfl
          · exact .inl rfl
          · exact .inr (col.colour_opposite (k, 0)).symm
          · exact .inl (col.colour_opposite (k, 1)).symm⟩
      obtain ⟨e, he⟩ := (freeComponent_eq_some_iff hw hz').1
        ((freeComponent_endPoint hw hz').symm.trans hzi)
      have hz₀ : Reaches W z := ⟨0, hzc⟩
      cases e
      · exact hfree (he.meets hz₀)
      · refine hfree (reaches_of_cross hw hz (Leads.meets ?_ hz₀))
        have := (he.cross hw hz).symm hw (by simpa [dirEnd, hz'.cross_cross hw] using hz')
        simpa [dirEnd, hz'.cross_cross hw] using this
    · obtain ⟨k, -, hk⟩ := Multiset.mem_map.1 h
      exact ⟨k, hk.trans hai⟩
  choose k hk using key
  simpa using Fintype.card_le_of_injective k fun i i' h =>
    Option.some.inj ((hk i).symm.trans (h ▸ hk i'))

end Published2.Links.SlicedTangle
