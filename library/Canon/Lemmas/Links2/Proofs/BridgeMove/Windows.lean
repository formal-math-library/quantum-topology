import Canon.Lemmas.BorderedKnot.Invariance.Topology.DerivedMoves

/-!
# Further moves of pieces

The local moves of pieces take away curls at maxima and contain one braid relation.  Curls at minima
and the braid relations with other heights of the strands follow from them.

## Main results

* `Published2.Links.BridgeMove.windowEquiv_min`: a crossing above a minimum is taken away.
* `Published2.Links.BridgeMove.isThird`: the braid relations.
-/

open BorderedKnot Diagram

namespace Published2.Links.BridgeMove

/-- A crossing above a minimum is taken away. -/
theorem windowEquiv_min (p a : Bool) : WindowEquiv [a, !a] []
    [(.min, 1, false)] [Piece.crossing p 1, (.min, 1, false)] := by
  have h1 := ((windowEquiv_curlL (!p) a).shift [] [!a]).inside (l₀ := [a, !a]) (before := [])
    (after := [(.min, 1, false)]) (m₀ := []) rfl (by cases a <;> rfl)
  have h2 := (PieceMove.commute .min .min 1 1 false false le_rfl (by simp) (by simp)).windowEquiv
    [a, !a] [] [(.max, 1, !a), Piece.crossing (!p) 2] [] (by cases p <;> cases a <;> rfl)
    (by cases p <;> cases a <;> rfl)
  have h3 := (PieceMove.tridentMin (!p) 2).windowEquiv [a, !a] [] [(.max, 1, !a)]
    [(.min, 1, false)] (by cases p <;> cases a <;> rfl) (by cases p <;> cases a <;> rfl)
  have h4 := (PieceMove.commute .max (Piece.crossing p 3).1 1 3 (!a) false le_rfl (by simp)
    (by cases p <;> simp [Piece.crossing])).windowEquiv [a, !a] [] []
    [(.min, 2, false), (.min, 1, false)] (by cases p <;> cases a <;> rfl)
    (by cases p <;> cases a <;> rfl)
  have h5 := (PieceMove.zag 1 (!a)).windowEquiv [a, !a] [] [Piece.crossing p 1]
    [(.min, 1, false)] (by cases p <;> cases a <;> rfl) (by cases p <;> cases a <;> rfl)
  rw [Bool.not_not] at h3
  exact .trans _ _ _ (.symm _ _ h1) (.trans _ _ _ h2 (.trans _ _ _ h3 (.trans _ _ _ h4 h5)))

/-- The braid relation between three crossings of the given kinds. -/
def IsThird (p q r : Bool) : Prop :=
  ∀ a b c, WindowEquiv [a, b, c] [c, b, a] [Piece.crossing p 1, Piece.crossing q 2,
    Piece.crossing r 1] [Piece.crossing r 2, Piece.crossing q 1, Piece.crossing p 2]

/-- The braid relation with its last crossing on the other side. -/
theorem IsThird.last {p q r : Bool} (h : IsThird p q r) : IsThird q p (!r) := fun a b c => by
  have h1 := (PieceMove.cancel (!r) 2).windowEquiv [a, b, c] [c, b, a] []
    [Piece.crossing q 1, Piece.crossing p 2, Piece.crossing (!r) 1]
    (by cases p <;> cases q <;> cases r <;> rfl) (by cases p <;> cases q <;> cases r <;> rfl)
  have h2 := (h a c b).inside (before := [Piece.crossing (!r) 2])
    (after := [Piece.crossing (!r) 1]) (l₀ := [a, b, c]) (m₀ := [c, b, a])
    (by cases r <;> rfl) (by cases r <;> rfl)
  have h3 := (PieceMove.cancel r 1).windowEquiv [a, b, c] [c, b, a]
    [Piece.crossing (!r) 2, Piece.crossing p 1, Piece.crossing q 2] []
    (by cases p <;> cases q <;> cases r <;> rfl) (by cases p <;> cases q <;> cases r <;> rfl)
  rw [Bool.not_not] at h1
  exact .trans _ _ _ (.symm _ _ h1) (.trans _ _ _ (.symm _ _ h2) h3)

/-- The braid relation with its first crossing on the other side. -/
theorem IsThird.first {p q r : Bool} (h : IsThird p q r) : IsThird (!p) r q := fun a b c => by
  have h1 := (PieceMove.cancel p 2).windowEquiv [a, b, c] [c, b, a]
    [Piece.crossing (!p) 1, Piece.crossing r 2, Piece.crossing q 1] []
    (by cases p <;> cases q <;> cases r <;> rfl) (by cases p <;> cases q <;> cases r <;> rfl)
  have h2 := (h b a c).inside (before := [Piece.crossing (!p) 1])
    (after := [Piece.crossing (!p) 2]) (l₀ := [a, b, c]) (m₀ := [c, b, a])
    (by cases p <;> rfl) (by cases p <;> rfl)
  have h3 := (PieceMove.cancel (!p) 1).windowEquiv [a, b, c] [c, b, a] []
    [Piece.crossing q 2, Piece.crossing r 1, Piece.crossing (!p) 2]
    (by cases p <;> cases q <;> cases r <;> rfl) (by cases p <;> cases q <;> cases r <;> rfl)
  rw [Bool.not_not] at h3
  exact .trans _ _ _ (.symm _ _ h1) (.trans _ _ _ (.symm _ _ h2) h3)

/-- **The braid relations** between three strands at different heights. -/
theorem isThird {p q r : Bool} (h : p = q ∨ q = r) : IsThird p q r := by
  have h0 : IsThird true true true := windowEquiv_braid
  have h1 := h0.last.first
  revert h
  cases p <;> cases q <;> cases r <;> intro h
  exacts [h1.last, h1, by simp at h, h0.first, h0.first.last, by simp at h, h0.last, h0]

end Published2.Links.BridgeMove
