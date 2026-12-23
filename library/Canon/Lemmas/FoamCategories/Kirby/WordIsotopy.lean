/-
Moves of planar words are regular isotopies of directed diagrams.
-/
import Canon.Lemmas.FoamCategories.Kirby.WordMoves

/-!
# Moves of planar words are regular isotopies

A diagram of directed strands has a planar word, its cups, caps and crossings by their places.  A
move of this word lifts to the diagram: the strands that are met take their directions along.

## Main results

* `FoamCat.WordMove.exists_regularIsotopic`: **a move of the word of a diagram is a regular
  isotopy of the diagram**.
-/

namespace FoamCat

open Diagram.Layered PlanarPiece

variable {r : ℕ}

namespace WordIsotopy

/-- Layers of directed strands that form a diagram from one word of strands to another one. -/
abbrev IsDiagram (e : List (TangleStrand r)) (D : List (TangleLayer r))
    (e₁ : List (TangleStrand r)) : Prop :=
  IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim e D e₁

/-- Regularly isotopic diagrams of directed strands between the same two words of strands. -/
def Isotopic (e e₁ : List (TangleStrand r)) (D D' : List (TangleLayer r)) : Prop :=
  ∃ (h : IsDiagram e D e₁) (h' : IsDiagram e D' e₁), RegularIsotopic ⟨D, h⟩ ⟨D', h'⟩

namespace Isotopic

variable {e e₁ : List (TangleStrand r)} {D D' D'' : List (TangleLayer r)}

/-- A diagram is isotopic to itself. -/
theorem refl (h : IsDiagram e D e₁) : Isotopic e e₁ D D :=
  ⟨h, h, .refl _⟩

/-- An isotopy backwards. -/
theorem symm (h : Isotopic e e₁ D D') : Isotopic e e₁ D' D :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- One isotopy after another. -/
theorem trans (h : Isotopic e e₁ D D') (h' : Isotopic e e₁ D' D'') : Isotopic e e₁ D D'' :=
  ⟨h.1, h'.2.1, h.2.2.trans _ _ _ h'.2.2⟩

/-- A local move among further strands, after and before further layers. -/
theorem of_move {p q : List (TangleStrand r)} {M M' : List (TangleLayer r)}
    (B C : List (TangleLayer r)) (hM : Move TangleStrand.reverse PEmpty.elim PEmpty.elim M M')
    (hD : D = B ++ M.map (Layer.whisker p q) ++ C)
    (hD' : D' = B ++ M'.map (Layer.whisker p q) ++ C)
    (h : IsDiagram e D e₁) (h' : IsDiagram e D' e₁) : Isotopic e e₁ D D' :=
  ⟨h, h', .rel _ _ ⟨B, C, M, M', p, q, hM, hD, hD'⟩⟩

end Isotopic

/-- Two diagrams follow one another. -/
theorem isDiagram_append {e e₁ : List (TangleStrand r)} {D D' : List (TangleLayer r)} :
    IsDiagram e (D ++ D') e₁ ↔ ∃ m, IsDiagram e D m ∧ IsDiagram m D' e₁ := by
  induction D generalizing e with
  | nil => simp [IsPath]
  | cons l D ih => simp [IsPath, ih, and_assoc]

/-- Isotopic diagrams stay isotopic between further layers. -/
theorem Isotopic.inside {w s t w' : List (TangleStrand r)} {B C D D' : List (TangleLayer r)}
    (h : Isotopic s t D D') (hB : IsDiagram w B s) (hC : IsDiagram t C w') :
    Isotopic w w' (B ++ D ++ C) (B ++ D' ++ C) := by
  have key (E : {E : List (TangleLayer r) // IsDiagram s E t}) : IsDiagram w (B ++ E.1 ++ C) w' :=
    isDiagram_append.2 ⟨t, isDiagram_append.2 ⟨s, hB, E.2⟩, hC⟩
  obtain ⟨h₁, h₂, h⟩ := h
  refine ⟨key ⟨D, h₁⟩, key ⟨D', h₂⟩, ?_⟩
  suffices ∀ E E' : {E : List (TangleLayer r) // IsDiagram s E t}, RegularIsotopic E E' →
      RegularIsotopic (⟨_, key E⟩ : {E : List (TangleLayer r) // IsDiagram w E w'}) ⟨_, key E'⟩
    from this _ _ h
  intro E E' h
  induction h with
  | rel E E' h =>
    obtain ⟨B', C', M, M', p, q, hM, e, e'⟩ := h
    exact .rel _ _ ⟨B ++ B', C' ++ C, M, M', p, q, hM, by simp [e], by simp [e']⟩
  | refl E => exact .refl _
  | symm E E' _ ih => exact .symm _ _ ih
  | trans E E' E'' _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- A strand turned twice is as before. -/
theorem reverse_reverse (x : TangleStrand r) : x.reverse.reverse = x := by
  simp [TangleStrand.reverse]

/-- The longer one of two beginnings of a list goes on from the shorter one. -/
theorem exists_middle {α : Type*} {x y z t : List α} (h : x ++ y = z ++ t)
    (hl : x.length ≤ z.length) : ∃ m, z = x ++ m ∧ y = m ++ t := by
  obtain ⟨m, hm⟩ := List.prefix_of_prefix_length_le (List.prefix_append x y)
    (h ▸ List.prefix_append z t) hl
  refine ⟨m, hm.symm, List.append_cancel_left (as := x) ?_⟩
  rw [h, ← hm, List.append_assoc]

/-- The same if the longer one has one more element. -/
theorem exists_middle_one {α : Type*} {x y z t : List α} (h : x ++ y = z ++ t)
    (hl : x.length + 1 = z.length) : ∃ s, z = x ++ [s] ∧ y = s :: t := by
  obtain ⟨m, rfl, rfl⟩ := exists_middle h (by omega)
  obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1 (by simpa using hl.symm : m.length = 1)
  exact ⟨s, rfl, rfl⟩

section Layers

variable {a b : List (TangleStrand r)} {g : Piece (TangleStrand r) PEmpty.{1}}
  {l : TangleLayer r} {i : ℕ}

/-- The strands on the left of a piece give its place. -/
theorem length_eq_place : a.length = (ofLayer (a, g, b)).place := by
  rcases g with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals rfl

/-- The number of strands that enter a piece. -/
theorem length_dom :
    (g.dom TangleStrand.reverse PEmpty.elim).length = (ofLayer (a, g, b)).ins := by
  rcases g with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals rfl

/-- The number of strands that leave a piece. -/
theorem length_cod :
    (g.cod TangleStrand.reverse PEmpty.elim).length = (ofLayer (a, g, b)).outs := by
  rcases g with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals rfl

/-- A piece with other strands on its left. -/
theorem ofLayer_eq_move {a' b' : List (TangleStrand r)} {q : PlanarPiece} {c c' : ℕ}
    (h : ofLayer (a, g, b) = q.move c) (hl : a'.length + c = a.length + c') :
    ofLayer (a', g, b') = q.move c' := by
  rcases g with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals
    rcases q with i | i | ⟨i, o'⟩ <;> simp [ofLayer, PlanarPiece.move] at h ⊢
  · omega
  · omega
  · exact ⟨by omega, h.2⟩

/-- The number of strands above a layer. -/
theorem length_layer_cod (l : TangleLayer r) :
    (l.cod TangleStrand.reverse PEmpty.elim).length =
      (ofLayer l).after (l.dom TangleStrand.reverse PEmpty.elim).length := by
  rcases l with ⟨a, f | x | x | ⟨x, y, o⟩, b⟩
  · exact f.elim
  all_goals simp [ofLayer, PlanarPiece.after, Layer.cod, Layer.dom, Piece.cod, Piece.dom] <;> omega

/-- A layer whose planar piece is a cup. -/
theorem exists_eq_cup (h : ofLayer l = .cup i) :
    ∃ a x b, l = (a, Piece.cup x, b) ∧ a.length = i := by
  rcases l with ⟨a, f | x | x | ⟨x, y, o⟩, b⟩
  · exact f.elim
  · simp [ofLayer] at h
  · exact ⟨a, x, b, rfl, by simpa [ofLayer] using h⟩
  · simp [ofLayer] at h

/-- A layer whose planar piece is a cap. -/
theorem exists_eq_cap (h : ofLayer l = .cap i) :
    ∃ a x b, l = (a, Piece.cap x, b) ∧ a.length = i := by
  rcases l with ⟨a, f | x | x | ⟨x, y, o⟩, b⟩
  · exact f.elim
  · exact ⟨a, x, b, rfl, by simpa [ofLayer] using h⟩
  · simp [ofLayer] at h
  · simp [ofLayer] at h

/-- A layer whose planar piece is a crossing. -/
theorem exists_eq_cross {o : Bool} (h : ofLayer l = .cross i o) :
    ∃ a x y b, l = (a, Piece.cross x y o, b) ∧ a.length = i := by
  rcases l with ⟨a, f | x | x | ⟨x, y, o'⟩, b⟩
  · exact f.elim
  · simp [ofLayer] at h
  · simp [ofLayer] at h
  · simp only [ofLayer, Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨a, x, y, b, by rw [← h.2]; rfl, h.1⟩

end Layers

section Moves

variable (a b m : List (TangleStrand r)) (g h : Piece (TangleStrand r) PEmpty.{1})
  (x z : TangleStrand r) (o : Bool)

/-- Two pieces side by side are met in either order. -/
theorem isotopic_exchange :
    Isotopic (a ++ g.dom TangleStrand.reverse PEmpty.elim ++ m ++
        h.dom TangleStrand.reverse PEmpty.elim ++ b)
      (a ++ g.cod TangleStrand.reverse PEmpty.elim ++ m ++
        h.cod TangleStrand.reverse PEmpty.elim ++ b)
      [(a, g, m ++ (h.dom TangleStrand.reverse PEmpty.elim ++ b)),
        (a ++ g.cod TangleStrand.reverse PEmpty.elim ++ m, h, b)]
      [(a ++ g.dom TangleStrand.reverse PEmpty.elim ++ m, h, b),
        (a, g, m ++ (h.cod TangleStrand.reverse PEmpty.elim ++ b))] := by
  refine .of_move [] [] (.inl ⟨g, h, m, rfl, rfl⟩) (p := a) (q := b) ?_ ?_ ?_ ?_ <;>
    simp [IsPath, Layer.dom, Layer.cod, Layer.whisker]

/-- A crossing followed by the crossing back. -/
theorem isotopic_cross_cross (B C : List (TangleLayer r)) {w w' : List (TangleStrand r)}
    (h : IsDiagram w (B ++ [(a, Piece.cross x z o, b), (a, Piece.cross z x (!o), b)] ++ C) w')
    (h' : IsDiagram w (B ++ C) w') :
    Isotopic w w'
      (B ++ [(a, Piece.cross x z o, b), (a, Piece.cross z x (!o), b)] ++ C) (B ++ C) :=
  .of_move B C (.inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨x, z, o, rfl, rfl⟩)
    (p := a) (q := b) (by simp [Layer.whisker]) (by simp) h h'

/-- A strand to the right of a cap passes it, over or under both of its legs. -/
theorem isotopic_pairCap_left :
    Isotopic (a ++ [x.reverse, x, z] ++ b) (a ++ [z] ++ b)
      [(a ++ [x.reverse], Piece.cross x z o, b), (a, Piece.cross x.reverse z o, x :: b),
        (a ++ [z], Piece.cap x, b)]
      [(a, Piece.cap x, z :: b)] := by
  have h₁ : Isotopic (a ++ [x.reverse, x, z] ++ b) (a ++ [z] ++ b)
      [(a ++ [x.reverse], Piece.cross x z o, b), (a ++ [x.reverse], Piece.cross z x (!o), b),
        (a, Piece.cap x, z :: b)]
      [(a ++ [x.reverse], Piece.cross x z o, b), (a, Piece.cross x.reverse z o, x :: b),
        (a ++ [z], Piece.cap x, b)] := by
    refine .of_move [(a ++ [x.reverse], Piece.cross x z o, b)] []
      (.inr <| .inr <| .inr <| .inl ⟨z, x, !o, rfl, rfl⟩) (p := a) (q := b) ?_ ?_ ?_ ?_ <;>
    simp [IsPath, Layer.dom, Layer.cod, Layer.whisker, Piece.dom, Piece.cod, Piece.cross, Piece.cap]
  exact h₁.symm.trans <| isotopic_cross_cross (a ++ [x.reverse]) b x z o []
    [(a, Piece.cap x, z :: b)] h₁.1
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cap])

/-- A strand to the left of a cap passes it, over or under both of its legs. -/
theorem isotopic_pairCap_right :
    Isotopic (a ++ [z, x.reverse, x] ++ b) (a ++ [z] ++ b)
      [(a, Piece.cross z x.reverse o, x :: b), (a ++ [x.reverse], Piece.cross z x o, b),
        (a, Piece.cap x, z :: b)]
      [(a ++ [z], Piece.cap x, b)] := by
  have h₁ : Isotopic (a ++ [z, x.reverse, x] ++ b) (a ++ [z] ++ b)
      [(a, Piece.cross z x.reverse o, x :: b), (a ++ [x.reverse], Piece.cross z x o, b),
        (a, Piece.cap x, z :: b)]
      [(a, Piece.cross z x.reverse o, x :: b), (a, Piece.cross x.reverse z (!o), x :: b),
        (a ++ [z], Piece.cap x, b)] := by
    refine .of_move [(a, Piece.cross z x.reverse o, x :: b)] []
      (.inr <| .inr <| .inr <| .inl ⟨z, x, o, rfl, rfl⟩) (p := a) (q := b) ?_ ?_ ?_ ?_ <;>
    simp [IsPath, Layer.dom, Layer.cod, Layer.whisker, Piece.dom, Piece.cod, Piece.cross, Piece.cap]
  exact h₁.trans <| isotopic_cross_cross a (x :: b) z x.reverse o [] [(a ++ [z], Piece.cap x, b)]
    h₁.2.1 (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cap])

/-- A strand to the left of a cup passes it, over or under both of its legs. -/
theorem isotopic_pairCup_left :
    Isotopic (a ++ [z] ++ b) (a ++ [x, x.reverse, z] ++ b)
      [(a ++ [z], Piece.cup x, b), (a, Piece.cross z x o, x.reverse :: b),
        (a ++ [x], Piece.cross z x.reverse o, b)]
      [(a, Piece.cup x, z :: b)] := by
  have h₁ : Isotopic (a ++ [z] ++ b) (a ++ [x, x.reverse, z] ++ b)
      [(a ++ [z], Piece.cup x, b), (a, Piece.cross z x o, x.reverse :: b),
        (a ++ [x], Piece.cross z x.reverse o, b)]
      [(a, Piece.cup x, z :: b), (a ++ [x], Piece.cross x.reverse z (!o), b),
        (a ++ [x], Piece.cross z x.reverse (!!o), b)] := by
    refine .of_move [] [(a ++ [x], Piece.cross z x.reverse o, b)]
      (.inr <| .inr <| .inr <| .inr <| .inl ⟨z, x, o, rfl, rfl⟩) (p := a) (q := b)
      ?_ ?_ ?_ ?_ <;>
    simp [IsPath, Layer.dom, Layer.cod, Layer.whisker, Piece.dom, Piece.cod, Piece.cross, Piece.cup]
  exact h₁.trans <| isotopic_cross_cross (a ++ [x]) b x.reverse z (!o) [(a, Piece.cup x, z :: b)] []
    h₁.2.1 (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cup])

/-- A strand to the right of a cup passes it, over or under both of its legs. -/
theorem isotopic_pairCup_right :
    Isotopic (a ++ [z] ++ b) (a ++ [z, x, x.reverse] ++ b)
      [(a, Piece.cup x, z :: b), (a ++ [x], Piece.cross x.reverse z o, b),
        (a, Piece.cross x z o, x.reverse :: b)]
      [(a ++ [z], Piece.cup x, b)] := by
  have h₁ : Isotopic (a ++ [z] ++ b) (a ++ [z, x, x.reverse] ++ b)
      [(a ++ [z], Piece.cup x, b), (a, Piece.cross z x (!o), x.reverse :: b),
        (a, Piece.cross x z (!!o), x.reverse :: b)]
      [(a, Piece.cup x, z :: b), (a ++ [x], Piece.cross x.reverse z o, b),
        (a, Piece.cross x z o, x.reverse :: b)] := by
    refine .of_move [] [(a, Piece.cross x z o, x.reverse :: b)]
      (.inr <| .inr <| .inr <| .inr <| .inl ⟨z, x, !o, rfl, rfl⟩) (p := a) (q := b)
      ?_ ?_ ?_ ?_ <;>
    simp [IsPath, Layer.dom, Layer.cod, Layer.whisker, Piece.dom, Piece.cod, Piece.cross, Piece.cup]
  exact h₁.symm.trans <| isotopic_cross_cross a (x.reverse :: b) z x (!o)
    [(a ++ [z], Piece.cup x, b)] [] h₁.1
    (by simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cup])

/-- A zigzag to the right of its strand straightens. -/
theorem isotopic_zigzag_left :
    Isotopic (a ++ [x] ++ b) (a ++ [x] ++ b)
      [(a, Piece.cup x, x :: b), (a ++ [x], Piece.cap x, b)] [] := by
  refine .of_move [] [] (.inr <| .inl ⟨x, rfl, rfl⟩) (p := a) (q := b) ?_ ?_ ?_ ?_ <;>
  simp [IsPath, Layer.dom, Layer.cod, Layer.whisker, Piece.dom, Piece.cod, Piece.cap, Piece.cup]

/-- A zigzag to the left of its strand straightens. -/
theorem isotopic_zigzag_right :
    Isotopic (a ++ [x.reverse] ++ b) (a ++ [x.reverse] ++ b)
      [(a ++ [x.reverse], Piece.cup x, b), (a, Piece.cap x, x.reverse :: b)] [] := by
  refine .of_move [] [] (.inr <| .inr <| .inl ⟨x, rfl, rfl⟩) (p := a) (q := b) ?_ ?_ ?_ ?_ <;>
  simp [IsPath, Layer.dom, Layer.cod, Layer.whisker, Piece.dom, Piece.cod, Piece.cap, Piece.cup]

end Moves

/-- Every diagram on `n` strands with the word `w` is regularly isotopic to one with the word
`w'`. -/
def Lifts (r n : ℕ) (w w' : List PlanarPiece) : Prop :=
  ∀ (e e₁ : List (TangleStrand r)) (D : List (TangleLayer r)), e.length = n →
    IsDiagram e D e₁ → D.map ofLayer = w →
      ∃ D' : List (TangleLayer r), D'.map ofLayer = w' ∧ Isotopic e e₁ D D'

/-- Two pieces side by side: the left one first to the right one first. -/
theorem lifts_exchange {n : ℕ} (p q : PlanarPiece) :
    Lifts r n [p, q.move (p.place + p.outs)] [q.move (p.place + p.ins), p] := by
  intro e e₁ D hn hD hw
  obtain ⟨l₁, D, rfl, hp, hw⟩ := List.map_eq_cons_iff.1 hw
  obtain ⟨l₂, D, rfl, hq, hw⟩ := List.map_eq_cons_iff.1 hw
  obtain rfl := List.map_eq_nil_iff.1 hw
  obtain ⟨a, g, b₁⟩ := l₁
  obtain ⟨a₂, h, b⟩ := l₂
  obtain ⟨rfl, hD, rfl⟩ := hD
  have ha := length_eq_place (a := a) (g := g) (b := b₁)
  have ha₂ := length_eq_place (a := a₂) (g := h) (b := b)
  have hi := length_dom (a := a) (g := g) (b := b₁)
  have ho := length_cod (a := a) (g := g) (b := b₁)
  rw [hp] at ha hi ho
  rw [hq, place_move] at ha₂
  simp only [Layer.dom, Layer.cod] at hD ⊢
  rw [List.append_assoc a₂] at hD
  obtain ⟨m, rfl, rfl⟩ := exists_middle hD (by rw [List.length_append]; omega)
  refine ⟨[(a ++ g.dom TangleStrand.reverse PEmpty.elim ++ m, h, b),
    (a, g, m ++ (h.cod TangleStrand.reverse PEmpty.elim ++ b))], ?_,
    by simpa only [List.append_assoc] using isotopic_exchange a b m g h⟩
  simp only [List.length_append] at ha₂
  rw [List.map_cons, List.map_cons, List.map_nil,
    ofLayer_eq_move hq (c' := p.place + p.ins) (by simp only [List.length_append]; omega),
    ofLayer_eq_move (q := p) (c := 0) (c' := 0) (by rw [hp, move_zero]) rfl, move_zero]

/-- Two pieces side by side: the right one first to the left one first. -/
theorem lifts_exchange_symm {n : ℕ} (p q : PlanarPiece) :
    Lifts r n [q.move (p.place + p.ins), p] [p, q.move (p.place + p.outs)] := by
  intro e e₁ D hn hD hw
  obtain ⟨l₂, D, rfl, hq, hw⟩ := List.map_eq_cons_iff.1 hw
  obtain ⟨l₁, D, rfl, hp, hw⟩ := List.map_eq_cons_iff.1 hw
  obtain rfl := List.map_eq_nil_iff.1 hw
  obtain ⟨a, g, b₁⟩ := l₁
  obtain ⟨a₂, h, b⟩ := l₂
  obtain ⟨rfl, hD, rfl⟩ := hD
  have ha := length_eq_place (a := a) (g := g) (b := b₁)
  have ha₂ := length_eq_place (a := a₂) (g := h) (b := b)
  have hi := length_dom (a := a) (g := g) (b := b₁)
  have ho := length_cod (a := a) (g := g) (b := b₁)
  rw [hp] at ha hi ho
  rw [hq, place_move] at ha₂
  simp only [Layer.dom, Layer.cod] at hD ⊢
  rw [List.append_assoc a₂] at hD
  obtain ⟨m, rfl, rfl⟩ := exists_middle hD.symm (by rw [List.length_append]; omega)
  refine ⟨[(a, g, m ++ (h.dom TangleStrand.reverse PEmpty.elim ++ b)),
    (a ++ g.cod TangleStrand.reverse PEmpty.elim ++ m, h, b)], ?_,
    by simpa only [List.append_assoc] using (isotopic_exchange a b m g h).symm⟩
  simp only [List.length_append] at ha₂
  rw [List.map_cons, List.map_cons, List.map_nil,
    ofLayer_eq_move hq (c' := p.place + p.outs) (by simp only [List.length_append]; omega),
    ofLayer_eq_move (q := p) (c := 0) (c' := 0) (by rw [hp, move_zero]) rfl, move_zero]

/-- A strand that crosses both legs of a cap moves off it. -/
theorem lifts_pairCap {n i j : ℕ} (o : Bool) (hij : j + 1 = i ∨ i + 1 = j) :
    Lifts r n [.cross i o, .cross j o, .cap i] [.cap j] := by
  intro e e₁ D hn hD hw
  obtain ⟨l₁, D, rfl, h₁, hw⟩ := List.map_eq_cons_iff.1 hw
  obtain ⟨l₂, D, rfl, h₂, hw⟩ := List.map_eq_cons_iff.1 hw
  obtain ⟨l₃, D, rfl, h₃, hw⟩ := List.map_eq_cons_iff.1 hw
  obtain rfl := List.map_eq_nil_iff.1 hw
  obtain ⟨a₁, x₁, y₁, b₁, rfl, k₁⟩ := exists_eq_cross h₁
  obtain ⟨a₂, x₂, y₂, b₂, rfl, k₂⟩ := exists_eq_cross h₂
  obtain ⟨a₃, x, b₃, rfl, k₃⟩ := exists_eq_cap h₃
  obtain ⟨rfl, hD, hD', rfl⟩ := hD
  change a₁ ++ [y₁, x₁] ++ b₁ = a₂ ++ [x₂, y₂] ++ b₂ at hD
  change a₂ ++ [y₂, x₂] ++ b₂ = a₃ ++ [x.reverse, x] ++ b₃ at hD'
  change ∃ D', _ ∧ Isotopic (a₁ ++ [x₁, y₁] ++ b₁) (a₃ ++ [] ++ b₃) _ D'
  rw [List.append_assoc, List.append_assoc] at hD hD'
  rcases hij with rfl | rfl
  · obtain ⟨s, rfl, h⟩ := exists_middle_one hD.symm (by omega)
    obtain ⟨t, rfl, h'⟩ := exists_middle_one hD' (by omega)
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h h'
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h'
    exact ⟨[(a₂, Piece.cap x₁, y₂ :: b₁)], by simp [ofLayer, Piece.cap, k₂],
      by simpa using isotopic_pairCap_left a₂ b₁ x₁ y₂ o⟩
  · obtain ⟨s, rfl, h⟩ := exists_middle_one hD (by omega)
    rw [List.append_assoc] at hD'
    obtain ⟨rfl, h'⟩ := List.append_inj hD' (by omega)
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h h'
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨rfl, rfl, rfl⟩ := h'
    exact ⟨[(a₁ ++ [x₁], Piece.cap y₂, b₂)], by simp [ofLayer, Piece.cap, k₁],
      by simpa using isotopic_pairCap_right a₁ b₂ y₂ x₁ o⟩

/-- A strand beside a cap moves over or under it. -/
theorem lifts_pairCap_symm {n i j : ℕ} (o : Bool) (hij : j + 1 = i ∨ i + 1 = j) (hi : i + 1 < n) :
    Lifts r n [.cap j] [.cross i o, .cross j o, .cap i] := by
  intro e e₁ D hn hD hw
  obtain ⟨l, D, rfl, h, hw⟩ := List.map_eq_cons_iff.1 hw
  obtain rfl := List.map_eq_nil_iff.1 hw
  obtain ⟨a, x, b, rfl, k⟩ := exists_eq_cap h
  obtain ⟨rfl, rfl⟩ := hD
  change (a ++ [x.reverse, x] ++ b).length = n at hn
  change ∃ D', _ ∧ Isotopic (a ++ [x.reverse, x] ++ b) (a ++ [] ++ b) _ D'
  simp only [List.length_append, List.length_cons, List.length_nil] at hn
  rcases hij with rfl | rfl
  · obtain ⟨z, b, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < b.length)
    refine ⟨_, ?_, by simpa using (isotopic_pairCap_left a b x z o).symm⟩
    simp [ofLayer, Piece.cap, Piece.cross, k]
  · obtain ⟨a, z, rfl⟩ : ∃ a' z, a = a' ++ [z] := by
      rcases List.eq_nil_or_concat a with rfl | ⟨a', z, h⟩
      · simp at k
      · exact ⟨a', z, by simpa using h⟩
    refine ⟨_, ?_, by simpa using (isotopic_pairCap_right a b x z o).symm⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at k
    simp [ofLayer, Piece.cap, Piece.cross]
    omega

/-- A strand that crosses both legs of a cup moves off it. -/
theorem lifts_pairCup {n i j : ℕ} (o : Bool) (hij : j + 1 = i ∨ i + 1 = j) :
    Lifts r n [.cup i, .cross j o, .cross i o] [.cup j] := by
  intro e e₁ D hn hD hw
  obtain ⟨l₁, D, rfl, h₁, hw⟩ := List.map_eq_cons_iff.1 hw
  obtain ⟨l₂, D, rfl, h₂, hw⟩ := List.map_eq_cons_iff.1 hw
  obtain ⟨l₃, D, rfl, h₃, hw⟩ := List.map_eq_cons_iff.1 hw
  obtain rfl := List.map_eq_nil_iff.1 hw
  obtain ⟨a₁, x, b₁, rfl, k₁⟩ := exists_eq_cup h₁
  obtain ⟨a₂, x₂, y₂, b₂, rfl, k₂⟩ := exists_eq_cross h₂
  obtain ⟨a₃, x₃, y₃, b₃, rfl, k₃⟩ := exists_eq_cross h₃
  obtain ⟨rfl, hD, hD', rfl⟩ := hD
  change a₁ ++ [x, x.reverse] ++ b₁ = a₂ ++ [x₂, y₂] ++ b₂ at hD
  change a₂ ++ [y₂, x₂] ++ b₂ = a₃ ++ [x₃, y₃] ++ b₃ at hD'
  change ∃ D', _ ∧ Isotopic (a₁ ++ [] ++ b₁) (a₃ ++ [y₃, x₃] ++ b₃) _ D'
  rw [List.append_assoc, List.append_assoc] at hD hD'
  rcases hij with rfl | rfl
  · obtain ⟨s, rfl, h⟩ := exists_middle_one hD.symm (by omega)
    obtain ⟨t, rfl, h'⟩ := exists_middle_one hD' (by omega)
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h h'
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h'
    exact ⟨[(a₂, Piece.cup y₂, x₂ :: b₁)], by simp [ofLayer, Piece.cup, k₂],
      by simpa using isotopic_pairCup_left a₂ b₁ y₂ x₂ o⟩
  · obtain ⟨s, rfl, h⟩ := exists_middle_one hD (by omega)
    rw [List.append_assoc] at hD'
    obtain ⟨rfl, h'⟩ := List.append_inj hD' (by omega)
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h h'
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨rfl, rfl, rfl⟩ := h'
    exact ⟨[(a₁ ++ [y₂], Piece.cup x, b₂)], by simp [ofLayer, Piece.cup, k₁],
      by simpa using isotopic_pairCup_right a₁ b₂ x y₂ o⟩

/-- A strand beside a cup moves over or under it. -/
theorem lifts_pairCup_symm {n i j : ℕ} (o : Bool) (hij : j + 1 = i ∨ i + 1 = j) (hi : i ≤ n) :
    Lifts r n [.cup j] [.cup i, .cross j o, .cross i o] := by
  intro e e₁ D hn hD hw
  obtain ⟨l, D, rfl, h, hw⟩ := List.map_eq_cons_iff.1 hw
  obtain rfl := List.map_eq_nil_iff.1 hw
  obtain ⟨a, x, b, rfl, k⟩ := exists_eq_cup h
  obtain ⟨rfl, rfl⟩ := hD
  change (a ++ [] ++ b).length = n at hn
  change ∃ D', _ ∧ Isotopic (a ++ [] ++ b) (a ++ [x, x.reverse] ++ b) _ D'
  simp only [List.length_append, List.length_nil] at hn
  rcases hij with rfl | rfl
  · obtain ⟨z, b, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < b.length)
    refine ⟨_, ?_, by simpa using (isotopic_pairCup_left a b x z o).symm⟩
    simp [ofLayer, Piece.cup, Piece.cross, k]
  · obtain ⟨a, z, rfl⟩ : ∃ a' z, a = a' ++ [z] := by
      rcases List.eq_nil_or_concat a with rfl | ⟨a', z, h⟩
      · simp at k
      · exact ⟨a', z, by simpa using h⟩
    refine ⟨_, ?_, by simpa using (isotopic_pairCup_right a b x z o).symm⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at k
    simp [ofLayer, Piece.cup, Piece.cross]
    omega

/-- A zigzag straightens. -/
theorem lifts_zigzag {n i j : ℕ} (hij : j + 1 = i ∨ i + 1 = j) :
    Lifts r n [.cup j, .cap i] [] := by
  intro e e₁ D hn hD hw
  obtain ⟨l₁, D, rfl, h₁, hw⟩ := List.map_eq_cons_iff.1 hw
  obtain ⟨l₂, D, rfl, h₂, hw⟩ := List.map_eq_cons_iff.1 hw
  obtain rfl := List.map_eq_nil_iff.1 hw
  obtain ⟨a₁, x, b₁, rfl, k₁⟩ := exists_eq_cup h₁
  obtain ⟨a₂, y, b₂, rfl, k₂⟩ := exists_eq_cap h₂
  obtain ⟨rfl, hD, rfl⟩ := hD
  change a₁ ++ [x, x.reverse] ++ b₁ = a₂ ++ [y.reverse, y] ++ b₂ at hD
  change ∃ D', _ ∧ Isotopic (a₁ ++ [] ++ b₁) (a₂ ++ [] ++ b₂) _ D'
  rw [List.append_assoc, List.append_assoc] at hD
  refine ⟨[], rfl, ?_⟩
  rcases hij with rfl | rfl
  · obtain ⟨s, rfl, h⟩ := exists_middle_one hD (by omega)
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, h, rfl⟩ := h
    obtain rfl : x = y := by rw [← reverse_reverse x, h, reverse_reverse]
    simpa using isotopic_zigzag_left a₁ b₂ x
  · obtain ⟨s, rfl, h⟩ := exists_middle_one hD.symm (by omega)
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simpa using isotopic_zigzag_right a₂ b₁ y

/-- A strand bends to a zigzag. -/
theorem lifts_zigzag_symm {n i j : ℕ} (hij : j + 1 = i ∨ i + 1 = j) (hi : i ≤ n) (hj : j ≤ n) :
    Lifts r n [] [.cup j, .cap i] := by
  intro e e₁ D hn hD hw
  obtain rfl := List.map_eq_nil_iff.1 hw
  obtain rfl := hD
  obtain ⟨a, s, b, rfl, k⟩ : ∃ a s b, e = a ++ [s] ++ b ∧ a.length = min i j := by
    have hm : min i j < e.length := by omega
    exact ⟨e.take (min i j), e[min i j], e.drop (min i j + 1), by simp, by simp; omega⟩
  rcases hij with rfl | rfl
  · refine ⟨_, ?_, (isotopic_zigzag_left a b s).symm⟩
    simp [ofLayer, Piece.cup, Piece.cap]
    omega
  · refine ⟨_, ?_, by simpa only [reverse_reverse] using (isotopic_zigzag_right a b s.reverse).symm⟩
    simp [ofLayer, Piece.cup, Piece.cap]
    omega

/-- One lift after another. -/
theorem Lifts.trans {n : ℕ} {u v w : List PlanarPiece} (h : Lifts r n u v) (h' : Lifts r n v w) :
    Lifts r n u w := by
  intro e e₁ D hn hD hw
  obtain ⟨D', hw', i⟩ := h e e₁ D hn hD hw
  obtain ⟨D'', hw'', i'⟩ := h' e e₁ D' hn i.2.1 hw'
  exact ⟨D'', hw'', i.trans i'⟩

/-- A lift above a further piece. -/
theorem Lifts.cons {n : ℕ} {w w' : List PlanarPiece} (p : PlanarPiece)
    (h : Lifts r (p.after n) w w') : Lifts r n (p :: w) (p :: w') := by
  intro e e₁ D hn hD hw
  obtain ⟨l, D, rfl, rfl, k⟩ := List.map_eq_cons_iff.1 hw
  obtain ⟨rfl, hD⟩ := hD
  obtain ⟨D', hw', i⟩ := h _ e₁ D (by rw [length_layer_cod, hn]) hD k
  exact ⟨l :: D', by rw [List.map_cons, hw'],
    by simpa using i.inside (B := [l]) (C := []) ⟨rfl, rfl⟩ rfl⟩

/-- A lift below further pieces. -/
theorem Lifts.append {n : ℕ} {w w' : List PlanarPiece} (v : List PlanarPiece)
    (h : Lifts r n w w') : Lifts r n (w ++ v) (w' ++ v) := by
  intro e e₁ D hn hD hw
  obtain ⟨D, E, rfl, k, rfl⟩ := List.map_eq_append_iff.1 hw
  obtain ⟨m, hD, hE⟩ := isDiagram_append.1 hD
  obtain ⟨D', hw', i⟩ := h e m D hn hD k
  exact ⟨D' ++ E, by rw [List.map_append, hw'],
    by simpa using i.inside (B := []) rfl hE⟩

/-- Every move of words lifts, in both directions. -/
theorem lifts_of_wordMove {n : ℕ} {w w' : List PlanarPiece} (h : WordMove n w w') :
    Lifts r n w w' ∧ Lifts r n w' w := by
  induction h with
  | exchange p q => exact ⟨lifts_exchange p q, lifts_exchange_symm p q⟩
  | pairCap o hij hi => exact ⟨lifts_pairCap o hij, lifts_pairCap_symm o hij hi⟩
  | pairCup o hij hi => exact ⟨lifts_pairCup o hij, lifts_pairCup_symm o hij hi⟩
  | zigzag hij hi hj => exact ⟨lifts_zigzag hij, lifts_zigzag_symm hij hi hj⟩
  | refl n w =>
    exact ⟨fun e e₁ D _ hD hw => ⟨D, hw, .refl hD⟩, fun e e₁ D _ hD hw => ⟨D, hw, .refl hD⟩⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih'.2.trans ih.2⟩
  | cons p _ _ ih => exact ⟨ih.1.cons p, ih.2.cons p⟩
  | append v _ ih => exact ⟨ih.1.append v, ih.2.append v⟩

end WordIsotopy

/-- **A move of the word of a diagram is a regular isotopy of the diagram**: if the planar word of a
diagram `D` of directed strands is moved to `w`, then `D` is regularly isotopic to a diagram between
the same strands with the word `w`. -/
theorem WordMove.exists_regularIsotopic {e e₁ : List (TangleStrand r)} {w : List PlanarPiece}
    (D : {ls : List (TangleLayer r) //
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim e ls e₁})
    (h : WordMove e.length (D.1.map ofLayer) w) :
    ∃ D₁ : {ls : List (TangleLayer r) //
        IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim e ls e₁},
      D₁.1.map ofLayer = w ∧ RegularIsotopic D D₁ := by
  obtain ⟨D₁, hw, i⟩ := (WordIsotopy.lifts_of_wordMove h).1 e e₁ D.1 rfl D.2 rfl
  exact ⟨⟨D₁, i.2.1⟩, hw, i.2.2⟩

end FoamCat
