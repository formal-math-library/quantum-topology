import Canon.Lemmas.Jacobi.Strands.Symmetry.QuarterTurn
import Canon.Published2.LinkConfiguration.Chord
import Canon.Published3.Jacobi.StrandDiagrams

/-!
# Connected diagrams on strands

A piece, `Jacobi.Strands.Piece n`, is a connected diagram on `n` strands, that is, a diagram
`P : Published3.StrandJacobiDiagram n` with `P.IsConnected`.  A piece records one leg less than
there are, and that every vertex is joined to the first leg.

## Main definition

* `Published3.Links.ConnectedPieces.pieceEquiv`: the bijection of the two types.

## Main results

* `Published3.Links.ConnectedPieces.toTangleDiagram_pieceEquiv`: it keeps the diagram.
* `Published3.Links.ConnectedPieces.iso_twoLineChord`: the chord between two lines.
-/

namespace Published3.Links.ConnectedPieces

open _root_.Jacobi _root_.Jacobi.Strands

/-- A connected diagram has a leg. -/
theorem numLegs_ne_zero {n : ℕ} (P : StrandJacobiDiagram n) (h : P.IsConnected) :
    P.numLegs ≠ 0 := by
  intro h0
  obtain ⟨⟨v | l⟩, _⟩ := h
  · obtain ⟨l, _⟩ := P.linked_leg v
    exact (Fin.cast h0 l).elim0
  · exact (Fin.cast h0 l).elim0

/-- Pieces are the connected diagrams on the strands. -/
def pieceEquiv (n : ℕ) : Piece n ≃ {P : StrandJacobiDiagram n // P.IsConnected} where
  toFun P := ⟨⟨P.t, P.s + 1, P.graph, P.col, P.monotone, fun _ => ⟨0, P.connected _⟩, P.loopFree⟩,
    ⟨⟨.inr 0⟩, fun a b => (P.connected a).trans (P.connected b).symm⟩⟩
  invFun
    | ⟨⟨t, s + 1, graph, col, monotone, _, loopFree⟩, connected⟩ =>
      ⟨t, s, col, graph, monotone, loopFree, fun _ => connected.2 _ _⟩
    | ⟨⟨t, 0, graph, col, monotone, h, loopFree⟩, connected⟩ =>
      absurd rfl (numLegs_ne_zero ⟨t, 0, graph, col, monotone, h, loopFree⟩ connected)
  left_inv _ := rfl
  right_inv
    | ⟨⟨_, _ + 1, _, _, _, _, _⟩, _⟩ => rfl
    | ⟨⟨t, 0, graph, col, monotone, h, loopFree⟩, connected⟩ =>
      absurd rfl (numLegs_ne_zero ⟨t, 0, graph, col, monotone, h, loopFree⟩ connected)

/-- **The diagrams agree.** A piece and the connected diagram that belongs to it are the same Jacobi
diagram on the strands. -/
theorem toTangleDiagram_pieceEquiv {n : ℕ} (P : Piece n) :
    (pieceEquiv n P).1.toTangleDiagram = P.diagram :=
  rfl

/-- The piece `Jacobi.Strands.twoLineChord` is the chord between two strands. -/
theorem iso_twoLineChord (κ : Fin 2 → SiteKind) :
    TangleDiagram.Iso κ twoLineChord.diagram (Published2.LinkConfiguration.chord 0 1) := by
  refine .of_pair (D := twoLineChord.diagram) (E := Published2.LinkConfiguration.chord 0 1)
    (Equiv.equivOfIsEmpty (Fin 0) Empty) (Equiv.refl (Fin 2)) ?_ ?_
  · rintro (⟨v, _⟩ | l)
    · exact v.elim0
    · fin_cases l <;> rfl
  · intro s
    refine SiteKind.SameLegs.of_eq _ ?_
    fin_cases s <;> rfl

end Published3.Links.ConnectedPieces
