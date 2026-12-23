/-
Parameters of the strands of a framed tangle diagram on the plane diagram of its link.
-/
import Canon.Lemmas.Diagram.ParallelFamily
import Canon.Lemmas.FoamCategories.Kirby.CableLevels
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.LinkFraming
import Canon.Lemmas.FoamCategories.Kirby.SegmentEnds

/-!
# Parameters of strands

A framed tangle diagram without ends is read off a plane diagram of a link.  So every strand between
two of its layers has a parameter on its component, which changes only in crossings, and every
crossing of the plane diagram is that of one layer.

## Main definitions

* `FoamCat.StrandParameters`: parameters of the strands and of the crossings of the layers.

## Main results

* `FoamCat.FramedTangle.nonempty_strandParameters`: they exist.
-/

open Diagram Diagram.Layered Diagram.Sliced Function
open CautisKamnitzer (layerRow elementaryPiece)

noncomputable section

namespace FoamCat

variable {r : ℕ}

/-- The parameters from `s` to `t` of the component `i` keep the distance `δ` from those of all
crossings. -/
def IsClear (D : PlaneDiagram r) (δ : ℝ) (i : Fin r) (s t : ℝ) : Prop :=
  ∀ u ∈ Set.Icc s t, ∀ j a b, D.IsCrossingParam i j a b → δ ≤ |u - a|

/-- On the component `i` the parameter `θ` lies on the arc next to the crossing at the parameter
`a`: right after it if `b` holds, and otherwise before it. -/
def IsBeside (D : PlaneDiagram r) (δ : ℝ) (i : Fin r) (a θ : ℝ) (b : Bool) : Prop :=
  ∃ k : ℤ, if b then θ = a + 3 / 2 * δ + k * (2 * Real.pi)
    else θ + k * (2 * Real.pi) ≤ a - δ ∧ IsClear D δ i (θ + k * (2 * Real.pi)) (a - δ)

/-- The direction of a strand as a sign. -/
def upSign (up : Bool) : ℝ := if up then 1 else -1

/-- **Parameters of the strands of a diagram** on the curves of `D`: `place` gives the parameter at
each level and place, `cross` those of the crossing of a layer, first that of the strand from the
lower left to the upper right.  They are the same along straight strands, cups and caps, and each
crossing of `D` is that of one layer, as it is drawn there. -/
structure StrandParameters (T : FramedTangle r [] []) (D : PlaneDiagram r) (δ : ℝ) where
  /-- The parameter at a level and place. -/
  place : ℕ × ℕ → ℝ
  /-- The parameters of the crossing of a layer. -/
  cross : ℕ → ℝ × ℝ
  left : ∀ j p e q, T.layers[j]? = some (p, e, q) → ∀ s < p.length, place (j, s) = place (j + 1, s)
  right : ∀ j p e q, T.layers[j]? = some (p, e, q) → ∀ s < q.length,
    place (j, p.length + (e.dom TangleStrand.reverse PEmpty.elim).length + s) =
      place (j + 1, p.length + (e.cod TangleStrand.reverse PEmpty.elim).length + s)
  cap : ∀ j p x q, T.layers[j]? = some (p, .inr (.inl x), q) →
    place (j, p.length) = place (j, p.length + 1)
  cup : ∀ j p x q, T.layers[j]? = some (p, .inr (.inr (.inl x)), q) →
    place (j + 1, p.length) = place (j + 1, p.length + 1)
  crossing : ∀ j p x y o q, T.layers[j]? = some (p, .inr (.inr (.inr (x, y, o))), q) →
    ∃ i i', x.1 = some i ∧ y.1 = some i' ∧ D.IsCrossingParam i i' (cross j).1 (cross j).2 ∧
      0 < upSign x.2 * upSign y.2 *
        planeDet (deriv (D i) (cross j).1) (deriv (D i') (cross j).2) ∧
      (o = true ↔ D.IsOver i (cross j).1) ∧
      IsBeside D δ i (cross j).1 (place (j, p.length)) (!x.2) ∧
      IsBeside D δ i (cross j).1 (place (j + 1, p.length + 1)) x.2 ∧
      IsBeside D δ i' (cross j).2 (place (j, p.length + 1)) (!y.2) ∧
      IsBeside D δ i' (cross j).2 (place (j + 1, p.length)) y.2
  clear : ∀ j s i up, (levelWord [] T.layers j)[s]? = some (some i, up) →
    ∀ i' a b, D.IsCrossingParam i i' a b →
      place (j, s) ≤ a - δ ∨ a + 3 / 2 * δ ≤ place (j, s)
  existsUnique : ∀ i i' a b, D.IsCrossingParam i i' a b → ∃! j, ∃ p x y o q i₁,
    T.layers[j]? = some (p, .inr (.inr (.inr (x, y, o))), q) ∧ x.1 = some i₁ ∧
      D i₁ (cross j).1 = D i a

namespace FramedTangle

variable (T : FramedTangle r [] [])

/-- The level and place of an end. -/
def endPoint (g : ℕ × Bool × ℕ) : ℕ × ℕ :=
  (T.layers.length - if g.2.1 then g.1 else g.1 + 1, g.2.2)

/-- The end at which the strand at a place, followed against its direction, enters a piece. -/
def backEnd (s : ℕ × ℕ) : ℕ × Bool × ℕ :=
  let up := ((levelWord [] T.layers s.1)[s.2]?).elim true Prod.snd
  (T.layers.length - if up then s.1 else s.1 + 1, up, s.2)

/-- The ends at which the strand at a place, followed against its direction, enters its first
crossing: there is one at most. -/
def sources (s : ℕ × ℕ) : Set (ℕ × Bool × ℕ) :=
  {z | FirstCross T.rows (T.backEnd s) z}

variable {T}

/-- The ends of straight strands. -/
theorem simpleEnds_replicate_id (n : ℕ) (b : Bool) :
    simpleEnds (List.replicate n Elementary.id) b = n := by
  simp [simpleEnds, Elementary.ends]

/-- The strands on one side of the piece of a layer: above it if `s` holds, and otherwise below. -/
def pieceWord (E : Piece (TangleStrand r) PEmpty.{1}) (s : Bool) : List (TangleStrand r) :=
  if s then E.cod TangleStrand.reverse PEmpty.elim else E.dom TangleStrand.reverse PEmpty.elim

/-- The words below and above a layer. -/
theorem levelWord_layer {j : ℕ} {p q : List (TangleStrand r)}
    {E : Piece (TangleStrand r) PEmpty.{1}} (hl : T.layers[j]? = some (p, E, q)) (s : Bool) :
    levelWord [] T.layers (j + s.toNat) = p ++ pieceWord E s ++ q := by
  cases s
  · exact (levelWord_eq T.isPath).1 j _ hl
  · rw [Bool.toNat_true, levelWord, hl]
    rfl

/-- The ends of the piece of a layer. -/
theorem ends_elementaryPiece (p q : List (TangleStrand r)) (E : Piece (TangleStrand r) PEmpty.{1})
    (s : Bool) :
    (elementaryPiece (TangleLayer.dropNames (p, E, q)).2.1).ends s = (pieceWord E s).length := by
  obtain f | x | x | ⟨x, y, o⟩ := E
  · exact f.elim
  · cases s <;> rfl
  · cases s <;> rfl
  · cases s <;> cases o <;> rfl

/-- The strands of the piece of a layer bear one name at their two ends and run from one to the
other. -/
theorem exists_strands_pieceWord {p q : List (TangleStrand r)}
    {E : Piece (TangleStrand r) PEmpty.{1}} {e : Elementary}
    (he : elementaryPiece (TangleLayer.dropNames (p, E, q)).2.1 = e) {side side' : Bool}
    {loc loc' : ℕ} (hloc : loc < e.ends side) (ht : e.through (side, loc) = (side', loc')) :
    ∃ x x' : TangleStrand r, (pieceWord E side)[loc]? = some x ∧
      (pieceWord E side')[loc']? = some x' ∧ x'.1 = x.1 ∧ (side = x.2 ↔ side' ≠ x'.2) := by
  have h2 : loc < 2 := hloc.trans_le (by cases e <;> cases side <;> simp [Elementary.ends])
  obtain f | x | x | ⟨x, y, o⟩ := E
  · exact f.elim
  · obtain rfl : Elementary.max = e := he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
    cases side
    · obtain rfl | rfl : loc = 0 ∨ loc = 1 := by omega
      · exact ⟨x.reverse, x, rfl, rfl, rfl, by simp [TangleStrand.reverse]⟩
      · exact ⟨x, x.reverse, rfl, rfl, rfl, by simp [TangleStrand.reverse]⟩
    · exact absurd hloc (Nat.not_lt_zero _)
  · obtain rfl : Elementary.min = e := he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
    cases side
    · exact absurd hloc (Nat.not_lt_zero _)
    · obtain rfl | rfl : loc = 0 ∨ loc = 1 := by omega
      · exact ⟨x, x.reverse, rfl, rfl, rfl, by simp [TangleStrand.reverse]⟩
      · exact ⟨x.reverse, x, rfl, rfl, rfl, by simp [TangleStrand.reverse]⟩
  · obtain ⟨rfl, rfl⟩ : side' = !side ∧ loc' = 1 - loc := by
      cases o <;> obtain rfl := he <;> exact (Prod.mk.inj ht).imp Eq.symm Eq.symm
    have hx : ∀ x : TangleStrand r, side = x.2 ↔ (!side) ≠ x.2 := fun x => by cases side <;> simp
    obtain rfl | rfl : loc = 0 ∨ loc = 1 := by omega
    · cases side
      · exact ⟨x, x, rfl, rfl, rfl, hx x⟩
      · exact ⟨y, y, rfl, rfl, rfl, hx y⟩
    · cases side
      · exact ⟨y, y, rfl, rfl, rfl, hx y⟩
      · exact ⟨x, x, rfl, rfl, rfl, hx x⟩

/-- The strand of a piece bears one name at its two ends and runs from one to the other. -/
theorem exists_strands_of_piece {j : ℕ} {l : TangleLayer r} (hl : T.layers[j]? = some l)
    {s₁ s₂ : List Elementary} {e : Elementary}
    (hrow : layerRow (TangleLayer.dropNames l) = s₁ ++ e :: s₂) (side : Bool) {loc : ℕ}
    (hloc : loc < e.ends side) {side' : Bool} {loc' : ℕ}
    (ht : e.through (side, loc) = (side', loc')) :
    ∃ x x' : TangleStrand r,
      (levelWord [] T.layers (j + side.toNat))[simpleEnds s₁ side + loc]? = some x ∧
      (levelWord [] T.layers (j + side'.toNat))[simpleEnds s₁ side' + loc']? = some x' ∧
      x'.1 = x.1 ∧ (side = x.2 ↔ side' ≠ x'.2) := by
  obtain ⟨p, E, q⟩ := l
  rw [levelWord_layer hl, levelWord_layer hl]
  have he := ends_elementaryPiece p q E
  rw [layerRow, List.append_eq_append_iff] at hrow
  simp only [show (TangleLayer.dropNames (p, E, q)).1.length = p.length by
    simp [TangleLayer.dropNames], show (TangleLayer.dropNames (p, E, q)).2.2.length = q.length by
    simp [TangleLayer.dropNames]] at hrow
  have hid : ∀ {n : ℕ} {a b : List Elementary}, List.replicate n Elementary.id = a ++ e :: b →
      e = .id ∧ (∀ s, simpleEnds a s = a.length) ∧ a.length < n := fun {n a b} h' => by
    have h1 := List.eq_replicate_iff.1 h'.symm
    have h2 : a = List.replicate a.length .id :=
      List.eq_replicate_iff.2 ⟨rfl, fun b hb => h1.2 b (by simp [hb])⟩
    refine ⟨h1.2 _ (by simp), fun s => ?_, by have := h1.1; simp at this; omega⟩
    rw [h2, simpleEnds_replicate_id, List.length_replicate]
  have hpiece : s₁ = List.replicate p.length Elementary.id →
      elementaryPiece (TangleLayer.dropNames (p, E, q)).2.1 = e → ∃ x x' : TangleStrand r,
      (p ++ pieceWord E side ++ q)[simpleEnds s₁ side + loc]? = some x ∧
      (p ++ pieceWord E side' ++ q)[simpleEnds s₁ side' + loc']? = some x' ∧
      x'.1 = x.1 ∧ (side = x.2 ↔ side' ≠ x'.2) := fun h₁ h₂ => by
    obtain ⟨x, x', hx, hx', h⟩ := exists_strands_pieceWord h₂ hloc ht
    refine ⟨x, x', ?_, ?_, h⟩ <;> rw [h₁, simpleEnds_replicate_id, List.append_assoc,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1, hx]
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx').1, hx']
  rcases hrow with ⟨_ | ⟨f, m⟩, hs, hr⟩ | ⟨_ | ⟨f, m⟩, hs, hr⟩
  · exact hpiece (by simpa using hs) (List.cons.inj hr).1
  · obtain ⟨rfl, hr'⟩ := List.cons.inj hr
    obtain ⟨rfl, hm, hlt⟩ := hid hr'
    obtain rfl : loc = 0 := Nat.lt_one_iff.1 hloc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
    have hq : ∀ s, (p ++ pieceWord E s ++ q)[simpleEnds s₁ s + 0]? = some q[m.length] := by
      intro s
      rw [hs, simpleEnds_append_cons, hm, simpleEnds_replicate_id, he]
      simp [Nat.add_assoc, hlt]
    exact ⟨q[m.length], q[m.length], hq _, hq _, rfl, by cases side <;> simp⟩
  · exact hpiece (by simpa using hs.symm) (List.cons.inj hr).1.symm
  · obtain ⟨rfl, hr'⟩ := List.cons.inj hr
    obtain ⟨rfl, hm, hlt⟩ := hid hs
    obtain rfl : loc = 0 := Nat.lt_one_iff.1 hloc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
    have hp : ∀ s, (p ++ pieceWord E s ++ q)[simpleEnds s₁ s + 0]? = some p[s₁.length] := by
      intro s
      rw [hm]
      simp [List.getElem?_append_left, hlt]
    exact ⟨p[s₁.length], p[s₁.length], hp _, hp _, rfl, by cases side <;> simp⟩


/-- The strand of a piece at an end. -/
theorem exists_strandAtEnd {g : ℕ × Bool × ℕ} (hg : IsEnd T.rows g) :
    ∃ x x' : TangleStrand r, T.strandAtEnd g = some x ∧
      T.strandAtEnd (Sliced.exit T.rows g) = some x' ∧ x'.1 = x.1 ∧
      (g.2.1 = x.2 ↔ (Sliced.exit T.rows g).2.1 ≠ x'.2) := by
  obtain ⟨s₁, e, s₂, loc, hrow, hloc, ha⟩ := hg.exists_piece
  obtain ⟨i, side, a⟩ := g
  obtain rfl : a = simpleEnds s₁ side + loc := ha
  obtain ⟨j, l, hij, hl, hs⟩ := T.exists_layer_of_getElem?_rows hrow
  rw [exit_eq T.rows i s₁ s₂ e hrow side loc hloc]
  have h : ∀ side a, T.strandAtEnd (i, side, a) =
      (levelWord [] T.layers (j + side.toNat))[a]? := fun side a => by
    rw [strandAtEnd]
    cases side <;> simp only [Bool.false_eq_true, if_true, if_false, Bool.toNat_true,
      Bool.toNat_false] <;> congr 2 <;> omega
  rw [h, h]
  exact exists_strands_of_piece hl hs.symm side hloc rfl

/-- A place of a layer at an end of its row. -/
theorem endPoint_eq {i j : ℕ} (hij : i + j + 1 = T.layers.length) (side : Bool) (a : ℕ) :
    T.endPoint (i, side, a) = (j + side.toNat, a) := by
  cases side <;> simp [endPoint] <;> omega

/-- Followed against its direction the strand at an end enters there, or on the other side. -/
theorem backEnd_endPoint {g : ℕ × Bool × ℕ} {x : TangleStrand r} (hg : IsEnd T.rows g)
    (hx : T.strandAtEnd g = some x) :
    T.backEnd (T.endPoint g) = if g.2.1 = x.2 then g else Sliced.cross g := by
  have hlen : g.1 < T.layers.length := by
    simpa [rows] using lt_length_of_lt_simpleEnds hg
  have hx' : (levelWord [] T.layers (T.endPoint g).1)[(T.endPoint g).2]? = some x := hx
  rw [backEnd, hx']
  obtain ⟨i, b, a⟩ := g
  obtain ⟨n, c⟩ := x
  dsimp only at hlen
  cases b <;> cases c <;> simp [endPoint, Sliced.cross] <;> omega

/-- **A piece without crossing** joins two places whose strand comes from the same crossing. -/
theorem sources_exit {g : ℕ × Bool × ℕ} (hg : IsEnd T.rows g) (hc : isCrossEnd T.rows g = false) :
    T.sources (T.endPoint g) = T.sources (T.endPoint (Sliced.exit T.rows g)) := by
  obtain ⟨x, x', hx, hx', -, h⟩ := T.exists_strandAtEnd hg
  rw [sources, sources, backEnd_endPoint hg hx, backEnd_endPoint hg.exit hx']
  refine Set.ext fun z => ?_
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  by_cases h' : g.2.1 = x.2
  · rw [if_pos h', if_neg (h.1 h')]
    exact (firstCross_next_iff hc).symm
  · rw [if_neg h', if_pos (not_not.1 (mt h.2 h'))]
    have key := firstCross_next_iff (D := z) (hg.isCrossEnd_exit.trans hc)
    rwa [Sliced.next, hg.exit_exit] at key

/-- The two places of a piece without crossing, by the row of its layer. -/
theorem sources_eq {j : ℕ} {l : TangleLayer r} (hl : T.layers[j]? = some l)
    {s₁ s₂ : List Elementary} {e : Elementary}
    (hrow : layerRow (TangleLayer.dropNames l) = s₁ ++ e :: s₂) (he : e.isCross = false)
    (side : Bool) {loc : ℕ} (hloc : loc < e.ends side) {side' : Bool} {loc' : ℕ}
    (ht : e.through (side, loc) = (side', loc')) :
    T.sources (j + side.toNat, simpleEnds s₁ side + loc) =
      T.sources (j + side'.toNat, simpleEnds s₁ side' + loc') := by
  obtain ⟨i, hij⟩ : ∃ i, i + j + 1 = T.layers.length :=
    ⟨T.layers.length - (j + 1), by have := (List.getElem?_eq_some_iff.1 hl).1; omega⟩
  have hrow' : T.rows[i]? = some (s₁ ++ e :: s₂) := hrow ▸ T.getElem?_rows hij hl
  have h := sources_exit (isEnd_of_piece hrow' side hloc)
    ((isCrossEnd_of_piece hrow' side hloc).trans he)
  rwa [exit_eq T.rows i s₁ s₂ e hrow' side loc hloc, ht, endPoint_eq hij, endPoint_eq hij] at h

variable {j : ℕ} {p q : List (TangleStrand r)}

/-- The straight strands before a piece. -/
theorem sources_left {e : Piece (TangleStrand r) PEmpty.{1}}
    (hl : T.layers[j]? = some (p, e, q)) {s : ℕ} (hs : s < p.length) :
    T.sources (j, s) = T.sources (j + 1, s) := by
  have hrow : layerRow (TangleLayer.dropNames (p, e, q)) = List.replicate s Elementary.id ++
      Elementary.id :: (List.replicate (p.length - (s + 1)) Elementary.id ++
        elementaryPiece (TangleLayer.dropNames (p, e, q)).2.1 ::
          List.replicate q.length Elementary.id) := by
    rw [layerRow, ← List.cons_append, ← List.append_assoc, ← List.replicate_succ,
      List.replicate_append_replicate]
    simp [TangleLayer.dropNames]
    omega
  simpa [simpleEnds_replicate_id] using
    sources_eq hl hrow rfl false (loc := 0) (side' := true) (loc' := 0) one_pos rfl

/-- The straight strands after a piece. -/
theorem sources_right {e : Piece (TangleStrand r) PEmpty.{1}}
    (hl : T.layers[j]? = some (p, e, q)) {s : ℕ} (hs : s < q.length) :
    T.sources (j, p.length + (e.dom TangleStrand.reverse PEmpty.elim).length + s) =
      T.sources (j + 1, p.length + (e.cod TangleStrand.reverse PEmpty.elim).length + s) := by
  have hrow : layerRow (TangleLayer.dropNames (p, e, q)) = (List.replicate p.length Elementary.id ++
      elementaryPiece (TangleLayer.dropNames (p, e, q)).2.1 :: List.replicate s Elementary.id) ++
      Elementary.id :: List.replicate (q.length - (s + 1)) Elementary.id := by
    rw [layerRow, List.append_assoc, List.cons_append, ← List.replicate_succ,
      List.replicate_append_replicate]
    simp [TangleLayer.dropNames]
    omega
  simpa [simpleEnds_append_cons, simpleEnds_replicate_id, ends_elementaryPiece, pieceWord] using
    sources_eq hl hrow rfl false (loc := 0) (side' := true) (loc' := 0) one_pos rfl

/-- The two legs of a cap. -/
theorem sources_cap {x : TangleStrand r} (hl : T.layers[j]? = some (p, .cap x, q)) :
    T.sources (j, p.length) = T.sources (j, p.length + 1) := by
  simpa [simpleEnds_replicate_id] using sources_eq hl
    (s₁ := List.replicate p.length Elementary.id) (e := .max)
    (s₂ := List.replicate q.length Elementary.id)
    (by simp [layerRow, TangleLayer.dropNames, Piece.cap, elementaryPiece]) rfl false
    (loc := 0) (side' := false) (loc' := 1) two_pos rfl

/-- The two legs of a cup. -/
theorem sources_cup {x : TangleStrand r} (hl : T.layers[j]? = some (p, .cup x, q)) :
    T.sources (j + 1, p.length) = T.sources (j + 1, p.length + 1) := by
  simpa [simpleEnds_replicate_id] using sources_eq hl
    (s₁ := List.replicate p.length Elementary.id) (e := .min)
    (s₂ := List.replicate q.length Elementary.id)
    (by simp [layerRow, TangleLayer.dropNames, Piece.cup, elementaryPiece]) rfl true
    (loc := 0) (side' := true) (loc' := 1) two_pos rfl

/-- The strand at an end is that at the other side of the line. -/
theorem strandAtEnd_cross {g : ℕ × Bool × ℕ} (hg : IsEnd T.rows g) :
    T.strandAtEnd (Sliced.cross g) = T.strandAtEnd g := by
  have ho := hg.isOuter T.isSliced_rows
  obtain ⟨i, b, a⟩ := g
  cases b
  · rfl
  · have hi : i ≠ 0 := by simpa [isOuter] using ho
    simp only [Sliced.cross, strandAtEnd, if_true, Bool.false_eq_true, if_false]
    congr 3
    omega

/-- There is a layer above every place. -/
theorem exists_layer_of_place {s : ℕ × ℕ} {x : TangleStrand r}
    (hx : (levelWord [] T.layers s.1)[s.2]? = some x) : ∃ l, T.layers[s.1]? = some l := by
  refine ⟨_, List.getElem?_eq_getElem (lt_of_not_ge fun hj => ?_)⟩
  obtain ⟨j, a⟩ := s
  obtain rfl | ⟨k, rfl⟩ := (Nat.eq_or_lt_of_le hj).imp_right Nat.exists_eq_add_of_lt
  · rw [(levelWord_eq T.isPath).2] at hx
    simp at hx
  · simp [levelWord] at hx

/-- A place is that of an end. -/
theorem exists_endPoint_eq {s : ℕ × ℕ} {x : TangleStrand r}
    (hx : (levelWord [] T.layers s.1)[s.2]? = some x) :
    ∃ g, IsEnd T.rows g ∧ T.endPoint g = s := by
  obtain ⟨⟨p, E, q⟩, hl⟩ := exists_layer_of_place hx
  obtain ⟨j, a⟩ := s
  obtain ⟨i, hij⟩ : ∃ i, i + j + 1 = T.layers.length :=
    ⟨T.layers.length - (j + 1), by have := (List.getElem?_eq_some_iff.1 hl).1; omega⟩
  refine ⟨(i, false, a), ?_, endPoint_eq hij false a⟩
  have h := levelWord_layer hl false
  rw [Bool.toNat_false, Nat.add_zero] at h
  have ha := (List.getElem?_eq_some_iff.1 hx).1
  simp only [h, List.length_append] at ha
  show a < simpleEnds (layer T.rows i) false
  rw [layer_eq_of_getElem? (T.getElem?_rows hij hl), layerRow, simpleEnds_append_cons,
    ends_elementaryPiece, simpleEnds_replicate_id, simpleEnds_replicate_id]
  simpa [TangleLayer.dropNames, Nat.add_assoc] using ha

/-- A strand bears the name of the strand at the crossing from which it comes. -/
theorem strandAtEnd_of_mem_sources {s : ℕ × ℕ} {x : TangleStrand r}
    (hx : (levelWord [] T.layers s.1)[s.2]? = some x) {z : ℕ × Bool × ℕ} (hz : z ∈ T.sources s) :
    z ∈ dartEnds T.rows ∧ ∃ u, T.strandAtEnd z = some (x.1, u) := by
  have hw := T.isSliced_rows
  obtain ⟨g, hg, rfl⟩ := exists_endPoint_eq hx
  obtain ⟨g', hg', hx', hb⟩ : ∃ g', IsEnd T.rows g' ∧ T.strandAtEnd g' = some x ∧
      T.backEnd (T.endPoint g) = g' := by
    rw [backEnd_endPoint hg hx]
    split
    · exact ⟨g, hg, hx, rfl⟩
    · exact ⟨_, hg.cross hw, (strandAtEnd_cross hg).trans hx, rfl⟩
  rw [sources, hb] at hz
  refine ⟨mem_dartEnds_iff.2 ⟨FirstCross.isEnd hw hz hg', FirstCross.isCrossEnd_eq hz⟩, ?_⟩
  obtain ⟨k, -, -, rfl⟩ := hz
  induction k with
  | zero => exact ⟨x.2, hx'⟩
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih
    have hk := hg'.iterate_next hw k
    obtain ⟨y, y', hy, hy', e, -⟩ := exists_strandAtEnd hk
    rw [iterate_succ_apply', Sliced.next, strandAtEnd_cross hk.exit, hy']
    obtain rfl := Option.some.inj (hu.symm.trans hy)
    exact ⟨y'.2, congrArg some (Prod.ext e rfl)⟩

/-- The crossing of a layer and the strands at its four ends. -/
theorem exists_crossing_of_layer {x y : TangleStrand r} {b : Bool}
    (hl : T.layers[j]? = some (p, .cross x y b, q)) :
    ∃ (i : ℕ) (c : Fin ((dartEnds T.rows).length / 4)), i + j + 1 = T.layers.length ∧
      isNegEnd T.rows (dartEnd T.rows (c, 0)) = !b ∧
      dartEnd T.rows (c, 0) = (i, false, p.length) ∧
      dartEnd T.rows (c, 1) = (i, false, p.length + 1) ∧
      dartEnd T.rows (c, 2) = (i, true, p.length + 1) ∧
      dartEnd T.rows (c, 3) = (i, true, p.length) ∧
      T.strandAtEnd (i, false, p.length) = some x ∧
      T.strandAtEnd (i, false, p.length + 1) = some y ∧
      T.strandAtEnd (i, true, p.length + 1) = some x ∧
      T.strandAtEnd (i, true, p.length) = some y := by
  obtain ⟨i, hij⟩ : ∃ i, i + j + 1 = T.layers.length :=
    ⟨T.layers.length - (j + 1), by have := (List.getElem?_eq_some_iff.1 hl).1; omega⟩
  have hrow := T.getElem?_rows hij hl
  obtain ⟨c, h0, h1, h2, h3⟩ := exists_crossing_dartEnd hrow (by cases b <;> rfl)
  simp only [simpleEnds_replicate_id, TangleLayer.dropNames, List.length_map] at h0 h1 h2 h3
  have hs : ∀ side a, T.strandAtEnd (i, side, a) =
      (levelWord [] T.layers (j + side.toNat))[a]? := fun side a =>
    congrArg (fun s : ℕ × ℕ => (levelWord [] T.layers s.1)[s.2]?) (endPoint_eq hij side a)
  refine ⟨i, c, hij, ?_, h0, h1, h2, h3, ?_⟩
  · have hp := pieceAt_eq T.rows i _ _ _ hrow false 0 (by cases b <;> exact two_pos)
    simp only [simpleEnds_replicate_id, TangleLayer.dropNames, List.length_map] at hp
    rw [h0, isNegEnd, ← Nat.add_zero p.length, hp]
    cases b <;> rfl
  · simp [hs, levelWord_layer hl, pieceWord, Piece.dom, Piece.cod, Piece.cross, -Bool.toNat_true,
      -Bool.toNat_false]

/-- A row has one crossing at most. -/
theorem crossing_eq_of_row_eq {c c' : Fin ((dartEnds T.rows).length / 4)}
    (h : (dartEnd T.rows (c, 0)).1 = (dartEnd T.rows (c', 0)).1) : c = c' := by
  obtain ⟨i, j, p, x, y, o, q, hij, hl, -, h0, -⟩ := T.exists_layer_of_crossing c
  obtain ⟨i', j', p', x', y', o', q', hij', hl', -, h0', -⟩ := T.exists_layer_of_crossing c'
  rw [h0, h0'] at h
  obtain rfl : i = i' := h
  obtain rfl : j = j' := by omega
  obtain rfl : p = p' := (Prod.mk.inj (Option.some.inj (hl.symm.trans hl'))).1
  exact (Prod.mk.inj (dartEnd_injective (h0.trans h0'.symm))).1

/-- The strands at a crossing come from crossings. -/
theorem nonempty_sources_dartEnd (d : Fin ((dartEnds T.rows).length / 4) × ZMod 4) :
    (T.sources (T.endPoint (dartEnd T.rows d))).Nonempty := by
  obtain ⟨hg, hc⟩ := mem_dartEnds_iff.1 (dartEnd_mem d)
  obtain ⟨x, -, hx, -⟩ := exists_strandAtEnd hg
  rw [sources, backEnd_endPoint hg hx]
  split
  · exact ⟨_, firstCross_self hc⟩
  · exact ⟨_, firstCross_edgeFun T.isSliced_rows d⟩

/-- A segment joins two places whose strand comes from the same crossing, or is part of a
crossing. -/
theorem sources_segment {t : ℕ × ℕ} {σ : Segment r} (hσ : segmentAt T.layers t = some σ) :
    T.sources σ.tail = T.sources σ.head ∨
      (T.sources σ.tail).Nonempty ∧ (T.sources σ.head).Nonempty := by
  have hup : ∀ (x : TangleStrand r) (a b : ℕ × ℕ),
      (T.sources a = T.sources b ∨ (T.sources a).Nonempty ∧ (T.sources b).Nonempty) →
        T.sources (Segment.ofUpward x a b).tail = T.sources (Segment.ofUpward x a b).head ∨
          (T.sources (Segment.ofUpward x a b).tail).Nonempty ∧
            (T.sources (Segment.ofUpward x a b).head).Nonempty := fun x a b h => by
    rw [Segment.ofUpward]
    split
    · exact h
    · exact h.imp Eq.symm And.symm
  obtain ⟨l, hl, hσ⟩ := Option.bind_eq_some_iff.1 hσ
  have hσ := List.mem_of_getElem? hσ
  obtain ⟨j, n⟩ := t
  obtain ⟨p, E, q⟩ := l
  simp only [layerSegments, List.mem_append, List.mem_mapIdx] at hσ
  rcases hσ with (⟨s, hs, rfl⟩ | hσ) | ⟨s, hs, rfl⟩
  · exact hup _ _ _ (Or.inl (sources_left hl hs))
  · obtain f | x | x | ⟨x, y, b⟩ := E
    · exact f.elim
    · obtain rfl := List.mem_singleton.1 hσ
      exact hup _ _ _ (Or.inl (sources_cap hl).symm)
    · obtain rfl := List.mem_singleton.1 hσ
      exact hup _ _ _ (Or.inl (sources_cup hl).symm)
    · obtain ⟨i, c, hij, -, h0, h1, h2, h3, -⟩ := T.exists_crossing_of_layer hl
      have hn := fun k => nonempty_sources_dartEnd (T := T) (c, k)
      have n0 := hn 0
      have n1 := hn 1
      have n2 := hn 2
      have n3 := hn 3
      rw [h0, endPoint_eq hij] at n0
      rw [h1, endPoint_eq hij] at n1
      rw [h2, endPoint_eq hij] at n2
      rw [h3, endPoint_eq hij] at n3
      rcases List.mem_cons.1 hσ with rfl | hσ
      · exact hup _ _ _ (Or.inr ⟨n0, n2⟩)
      · obtain rfl := List.mem_singleton.1 hσ
        exact hup _ _ _ (Or.inr ⟨n1, n3⟩)
  · exact hup _ _ _ (Or.inl (sources_right hl hs))

/-- If a closed curve has a crossing, the strands at all its places come from crossings. -/
theorem nonempty_sources {i : Fin r} {d : Fin ((dartEnds T.rows).length / 4) × ZMod 4} {u : Bool}
    (hd : T.strandAtEnd (dartEnd T.rows d) = some (some i, u)) {s : ℕ × ℕ} {u' : Bool}
    (hs : (levelWord [] T.layers s.1)[s.2]? = some (some i, u')) : (T.sources s).Nonempty := by
  obtain ⟨circ, ⟨-, -, -, hch⟩, hall⟩ := T.exists_circuit i
  -- a place is an end of a segment of the curve
  have hseg : ∀ {s : ℕ × ℕ} {u' : Bool}, (levelWord [] T.layers s.1)[s.2]? = some (some i, u') →
      ∃ t σ, t ∈ circ ∧ segmentAt T.layers t = some σ ∧ (σ.tail = s ∨ σ.head = s) := by
    intro s u' h
    obtain ⟨l, hl⟩ := exists_layer_of_place h
    rw [(levelWord_eq T.isPath).1 _ l hl] at h
    have hs := congrArg (fun L : List _ => L[s.2]?) (map_bottomSlots l s.1)
    simp only [List.getElem?_map, h, Option.map_some, Option.map_eq_some_iff] at hs
    obtain ⟨n, hn, σ, hσ, hσx⟩ := hs
    have hσ' : segmentAt T.layers (s.1, n) = some σ := by simp [segmentAt, hl, hσ]
    exact ⟨_, σ, hall _ _ hσ' hσx, hσ', ((isEnd_layerSegments hσ).1 s).2 (.inl ⟨rfl, hn⟩)⟩
  let P : ℕ × ℕ → Prop := fun t => ∀ σ, segmentAt T.layers t = some σ →
    (T.sources σ.tail).Nonempty ∧ (T.sources σ.head).Nonempty
  have hP : ∀ {t σ}, segmentAt T.layers t = some σ →
      ((T.sources σ.tail).Nonempty ∨ (T.sources σ.head).Nonempty) → P t := fun {t σ} hσ h τ hτ => by
    obtain rfl := Option.some.inj (hσ.symm.trans hτ)
    rcases sources_segment hσ with e | e
    · rw [e, or_self] at h
      exact ⟨e ▸ h, h⟩
    · exact e
  have hstep : ∀ ⦃a b⦄, Follows T.layers a b → P a → P b := by
    rintro a b ⟨σ, τ, hσ, hτ, e⟩ ha
    exact hP hτ (Or.inl (e ▸ (ha σ hσ).2))
  obtain ⟨t₀, σ₀, ht₀, hσ₀, h₀⟩ := hseg (s := T.endPoint (dartEnd T.rows d)) hd
  have hP₀ : P t₀ := hP hσ₀ (h₀.imp (fun e => by rw [e]; exact nonempty_sources_dartEnd d)
    fun e => by rw [e]; exact nonempty_sources_dartEnd d)
  have hcirc : ∀ t ∈ circ, P t := by
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ht₀
    have hch' := hch
    rw [List.append_assoc] at hch'
    have h₁ : ∀ t ∈ t₀ :: l₂ ++ (l₁ ++ t₀ :: l₂).take 1, P t :=
      List.IsChain.induction P _ (List.isChain_append.1 hch').2.1 hstep fun _ => hP₀
    refine fun t ht => List.IsChain.induction P _ hch hstep (fun hne => h₁ _ ?_) t
      (List.mem_append_left _ ht)
    refine List.mem_append_right _ ?_
    cases l₁ <;> simp
  obtain ⟨t, σ, ht, hσ, h⟩ := hseg hs
  obtain ⟨h₁, h₂⟩ := hcirc t ht σ hσ
  rcases h with rfl | rfl
  · exact h₁
  · exact h₂

end FramedTangle
/-- The arc that ends at a crossing lies before it. -/
theorem isBeside_next {D : PlaneDiagram r} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i j j' a b a' b', D.IsCrossingParam i j a b → D.IsCrossingParam i j' a' b' →
      a ≠ a' → 3 * δ ≤ |a - a'|) {i j j' : Fin r} {a b s t η : ℝ} (hη : 0 < η)
    (ha : D.IsCrossingParam i j a b) (hs : D.IsCrossingParam i j' s t) {k : ℤ}
    (hk : a - (s + η) = k * (2 * Real.pi))
    (hfree : ∀ θ ∈ Set.Ioo 0 η, D i (s + θ) ∉ D.crossings) :
    IsBeside D δ i a (s + 3 / 2 * δ) false := by
  have hper : ∀ t, D i (t + k * (2 * Real.pi)) = D i t := fun t => by
    simpa using (D.periodic i).int_mul k t
  have hs' : D.IsCrossingParam i j' (s + k * (2 * Real.pi)) t :=
    ⟨(hper s).trans hs.1, fun h => hs.2 ⟨h.1, by
      obtain ⟨m, hm⟩ := h.2
      exact ⟨m - k, by push_cast; linarith⟩⟩⟩
  have h3 := hsep i j j' a b _ t ha hs' (by intro h; linarith)
  rw [show a - (s + k * (2 * Real.pi)) = η by linarith, abs_of_pos hη] at h3
  refine ⟨k, ?_⟩
  rw [if_neg Bool.false_ne_true]
  refine ⟨by linarith, fun u hu l a' b' ha' => ?_⟩
  obtain ⟨hu₁, hu₂⟩ := hu
  by_contra hlt
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (not_le.1 hlt)
  have e : D i (s + (a' - k * (2 * Real.pi) - s)) = D i a' := by
    rw [← hper]
    congr 1
    ring
  exact hfree _ ⟨by linarith, by linarith⟩ ⟨i, l, a', b', e.symm, (e.trans ha'.1).symm, ha'.2⟩


/-- **The strands of a diagram have parameters** on the plane diagram off which it is read. -/
theorem FramedTangle.nonempty_strandParameters {T : FramedTangle r [] []}
    {o : (Sliced.toPD T.rows).Orientation} {D : PlaneDiagram r}
    {comp : (Sliced.toPD T.rows).Dart → Fin r} {par : (Sliced.toPD T.rows).Dart → ℝ}
    (hm : (Sliced.toPD T.rows).IsMarking o D comp par)
    (hc : ∀ c i, let g := (Sliced.dartEnds T.rows).getD (4 * c.val + i.val) (0, false, 0)
      ∃ up : Bool, T.strandAtEnd g = some (some (comp (c, i)), up) ∧ o.out (c, i) = (g.2.1 == up))
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i j j' a b a' b', D.IsCrossingParam i j a b → D.IsCrossingParam i j' a' b' →
      a ≠ a' → 3 * δ ≤ |a - a'|) :
    Nonempty (StrandParameters T D δ) := by
  classical
  generalize hP : Sliced.toPD T.rows = P at o comp par hm hc
  have hw := T.isSliced_rows
  obtain rfl : P = wordPD T.rows hw := hP.symm.trans (toPD_eq_wordPD _)
  have hd : ∀ d : (wordPD T.rows hw).Dart, ∃ x : TangleStrand r,
      T.strandAtEnd (dartEnd T.rows d) = some x ∧ x.1 = some (comp d) ∧
        o.out d = ((dartEnd T.rows d).2.1 == x.2) := fun d => by
    obtain ⟨up, h1, h2⟩ := hc d.1 d.2
    exact ⟨_, h1, rfl, h2⟩
  obtain ⟨hopp, hcross, hover, hdet, hbij, hnext, -⟩ := hm
  have hparam : ∀ d, ∃ j b, D.IsCrossingParam (comp d) j (par d) b := by
    rintro ⟨c, k⟩
    have h0 : D.IsCrossingParam (comp (c, 0)) (comp (c, 1)) (par (c, 0)) (par (c, 1)) := hcross c
    have h2 : comp (c, 2) = comp (c, 0) ∧ par (c, 2) = par (c, 0) := hopp (c, 0)
    have h3 : comp (c, 3) = comp (c, 1) ∧ par (c, 3) = par (c, 1) := hopp (c, 1)
    have hk : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases hk k with rfl | rfl | rfl | rfl
    · exact ⟨_, _, h0⟩
    · exact ⟨_, _, h0.symm⟩
    · rw [h2.1, h2.2]
      exact ⟨_, _, h0⟩
    · rw [h3.1, h3.2]
      exact ⟨_, _, h0.symm⟩
  -- the parameter of a place, from the crossing before it
  let F : Set (ℕ × Bool × ℕ) → ℝ := fun S =>
    if h : ∃ d, dartEnd T.rows d ∈ S then par h.choose + 3 / 2 * δ else 0
  have hF : ∀ s d, dartEnd T.rows d ∈ T.sources s → F (T.sources s) = par d + 3 / 2 * δ :=
    fun s d h => by
      have hex : ∃ d, dartEnd T.rows d ∈ T.sources s := ⟨d, h⟩
      simp only [F, dif_pos hex]
      rw [dartEnd_injective (FirstCross.unique hex.choose_spec h)]
  have hbeside : ∀ d, IsBeside D δ (comp d) (par d)
      (F (T.sources (T.endPoint (dartEnd T.rows d)))) (o.out d) := fun d => by
    obtain ⟨x, hx, -, hout⟩ := hd d
    obtain ⟨hD, hDc⟩ := mem_dartEnds_iff.1 (dartEnd_mem d)
    have hb := T.backEnd_endPoint hD hx
    cases ho : o.out d
    · rw [hout, beq_eq_false_iff_ne] at ho
      rw [if_neg ho] at hb
      rw [hF _ ((wordPD T.rows hw).edge d) (by
        rw [sources, hb]
        exact firstCross_edgeFun hw d)]
      obtain ⟨η, hη, ⟨hi, k, hk⟩, hfree⟩ := hnext ((wordPD T.rows hw).edge d) (by
        rw [o.out_edge, hout, beq_false_of_ne ho, Bool.not_false])
      rw [(wordPD T.rows hw).edge_edge] at hi hk
      obtain ⟨l, b, ha⟩ := hparam d
      obtain ⟨l', b', hs⟩ := hparam ((wordPD T.rows hw).edge d)
      rw [← hi] at hs hfree
      exact isBeside_next hδ hsep hη ha hs hk hfree
    · rw [hout, beq_iff_eq] at ho
      rw [if_pos ho] at hb
      rw [hF _ d (by
        rw [sources, hb]
        exact firstCross_self hDc)]
      exact ⟨0, by simp⟩
  -- the crossing of a layer
  let V : ℕ → ℝ × ℝ := fun j =>
    if h : ∃ c : (wordPD T.rows hw).Crossing, (dartEnd T.rows (c, 0)).1 + j + 1 = T.layers.length
    then (par (h.choose, 0), par (h.choose, 1)) else 0
  have hV : ∀ j c, (dartEnd T.rows (c, 0)).1 + j + 1 = T.layers.length →
      V j = (par (c, 0), par (c, 1)) := fun j c h => by
    have hex : ∃ c : (wordPD T.rows hw).Crossing,
        (dartEnd T.rows (c, 0)).1 + j + 1 = T.layers.length := ⟨c, h⟩
    have hs := hex.choose_spec
    simp only [V, dif_pos hex]
    rw [T.crossing_eq_of_row_eq (c := hex.choose) (c' := c) (by omega)]
  have hlayer : ∀ j p x y b q, T.layers[j]? = some (p, .inr (.inr (.inr (x, y, b))), q) →
      ∃ c, (dartEnd T.rows (c, 0)).1 + j + 1 = T.layers.length ∧ x.1 = some (comp (c, 0)) := by
    intro j p x y b q hl
    obtain ⟨i, c, hij, -, h0, -, -, -, s0, -⟩ := T.exists_crossing_of_layer hl
    obtain ⟨x', hx', hc', -⟩ := hd (c, 0)
    rw [h0, s0] at hx'
    obtain rfl := Option.some.inj hx'
    exact ⟨c, by rw [h0]; exact hij, hc'⟩
  refine ⟨⟨fun s => F (T.sources s), V, fun j p e q hl s hs => congrArg F (T.sources_left hl hs),
    fun j p e q hl s hs => congrArg F (T.sources_right hl hs),
    fun j p x q hl => congrArg F (T.sources_cap hl),
    fun j p x q hl => congrArg F (T.sources_cup hl), ?_, ?_, ?_⟩⟩
  · intro j p x y b q hl
    obtain ⟨i, c, hij, hneg, h0, h1, h2, h3, s0, s1, s2, s3⟩ := T.exists_crossing_of_layer hl
    obtain ⟨x0, t0, c0, o0⟩ := hd (c, 0)
    obtain ⟨x1, t1, c1, o1⟩ := hd (c, 1)
    obtain ⟨x2, t2, c2, o2⟩ := hd (c, 2)
    obtain ⟨x3, t3, c3, o3⟩ := hd (c, 3)
    have b0 := hbeside (c, 0)
    have b1 := hbeside (c, 1)
    have b2 := hbeside (c, 2)
    have b3 := hbeside (c, 3)
    rw [h0, s0] at t0
    rw [h1, s1] at t1
    rw [h2, s2] at t2
    rw [h3, s3] at t3
    obtain rfl := Option.some.inj t0
    obtain rfl := Option.some.inj t1
    obtain rfl := Option.some.inj t2
    obtain rfl := Option.some.inj t3
    rw [h0] at o0
    rw [h1] at o1
    rw [h2] at o2
    rw [h3] at o3
    rw [h0, T.endPoint_eq hij, o0] at b0
    rw [h1, T.endPoint_eq hij, o1] at b1
    rw [h2, T.endPoint_eq hij, o2] at b2
    rw [h3, T.endPoint_eq hij, o3] at b3
    have e2 : comp (c, 2) = comp (c, 0) ∧ par (c, 2) = par (c, 0) := hopp (c, 0)
    have e3 : comp (c, 3) = comp (c, 1) ∧ par (c, 3) = par (c, 1) := hopp (c, 1)
    rw [e2.1, e2.2] at b2
    rw [e3.1, e3.2] at b3
    rw [hV j c (by rw [h0]; exact hij)]
    refine ⟨comp (c, 0), comp (c, 1), c0, c1, hcross c, ?_, ?_, by simpa using b0,
      by simpa using b2, by simpa using b1, by simpa using b3⟩
    · have h := hdet c
      have hne := D.planeDet_deriv_ne_zero (hcross c).1 (hcross c).2
      rw [o0, o1] at h
      rw [upSign, upSign]
      cases hx : x.2 <;> cases hy : y.2 <;> simp [hx, hy] at h ⊢
      · exact h
      · exact lt_of_le_of_ne h hne
      · exact lt_of_le_of_ne h hne
      · exact h
    · have hodd : (wordPD T.rows hw).oddOver c = !b := by
        rw [← hneg]
        simp [PD.oddOver, PD.overOfOdd, dartEnd]
      have h := hover c
      rw [hodd] at h
      rw [D.isOver_xor (hcross c).1 (hcross c).2, ← h]
      simp
  · intro j s i up hs i' a b hab
    obtain ⟨c, -, hc⟩ := hbij.2.2
      (show D i a ∈ D.crossings from ⟨i, i', a, b, rfl, hab.1.symm, hab.2⟩)
    -- the component has a crossing, so the strand comes from one
    obtain ⟨d, rfl⟩ : ∃ d, comp d = i := by
      rcases D.no_triple hc.symm (hcross c).1 with h | h | h
      · exact ⟨_, h.1.symm⟩
      · exact absurd h (hcross c).2
      · exact ⟨_, h.1.symm⟩
    obtain ⟨x, hx, hx', -⟩ := hd d
    obtain ⟨z, hz⟩ := nonempty_sources (s := (j, s)) (d := d) (u := x.2) (by rw [hx, ← hx']) hs
    obtain ⟨hz', u, hu⟩ := strandAtEnd_of_mem_sources (s := (j, s)) hs hz
    obtain ⟨d', rfl⟩ := exists_dartEnd_eq hz'
    obtain ⟨x', hy, hy', -⟩ := hd d'
    obtain ⟨l, b', hp⟩ := hparam d'
    have hi : comp d' = comp d := by
      rw [hy] at hu
      rw [Option.some.inj hu] at hy'
      exact (Option.some.inj hy').symm
    rw [hi] at hp
    show F (T.sources (j, s)) ≤ _ ∨ _ ≤ F (T.sources (j, s))
    rw [hF _ _ hz]
    rcases eq_or_ne a (par d') with rfl | hne
    · exact Or.inr le_rfl
    · rcases le_abs.1 (hsep _ _ _ _ _ _ _ hab hp hne) with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  · intro i i' a b hab
    obtain ⟨c, -, hc⟩ := hbij.2.2
      (show D i a ∈ D.crossings from ⟨i, i', a, b, rfl, hab.1.symm, hab.2⟩)
    obtain ⟨m, j, p, x, y, b', q, hij, hl, -, h0, -⟩ := T.exists_layer_of_crossing c
    refine ⟨j, ?_, ?_⟩
    · obtain ⟨c', hj, hx⟩ := hlayer j p x y b' q hl
      obtain rfl : c' = c := T.crossing_eq_of_row_eq (by rw [h0]; omega)
      exact ⟨p, x, y, b', q, _, hl, hx, by rw [hV j c' hj]; exact hc⟩
    · rintro j' ⟨p', x', y', b'', q', i₁, hl', hx', he⟩
      obtain ⟨c', hj, hx⟩ := hlayer j' p' x' y' b'' q' hl'
      obtain rfl := Option.some.inj (hx'.symm.trans hx)
      rw [hV j' c' hj] at he
      obtain rfl : c' = c := hbij.2.1 trivial trivial (he.trans hc.symm)
      rw [h0] at hj
      omega

end FoamCat

end
