/-
Link diagrams read off closed planar words.
-/
import Canon.Bridge.Proofs.BarNatan.SaddlePieces
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.WordStrands

/-!
# Link diagrams read off planar words

A planar word without ends draws a link diagram.  A reading of the word as a given code names the
crossing of the code that each crossing of the word is and the edge or free circle of the code on
which each place of the word lies.

## Main definitions

* `FoamCat.WordReading`: readings of words as codes.
-/

open Canon (LinkDiagram)
open Canon.LinkHomology (MarkedPoint)

namespace FoamCat

/-- Two places of a word without strands below are the ends of a strand of one piece that takes no
part in a crossing. -/
def IsRun (w : List PlanarPiece) (s t : ℕ × ℕ) : Prop :=
  IsPlace 0 w s ∧ ∃ l q e, w[l]? = some q ∧ q.partner true e = q.partner false e ∧
    s = wordEndPlace l e ∧ t = wordEndPlace l (q.partner true e)

/-- **A reading of a planar word** without ends as the code `D`: every crossing of the code is a
piece of the word, and its slots are anticlockwise the corners of the piece, from the lower left one
on; every place of the word lies on one edge or free circle of the code, and strands of the word
that take no part in crossings join it to a crossing or to all places on its free circle. -/
structure WordReading (w : List PlanarPiece) (D : LinkDiagram) where
  /-- The place lies on the edge or free circle of this point. -/
  LiesOn : ℕ × ℕ → MarkedPoint D.toUnorientedDiagram → Prop
  /-- The number of the piece that a crossing is. -/
  piece : Fin D.numCrossings → ℕ
  /-- The slot at the lower left corner. -/
  slot : Fin D.numCrossings → Fin 4
  piece_injective : Function.Injective piece
  exists_piece : ∀ l i o, w[l]? = some (.cross i o) → ∃ c, piece c = l
  exists_liesOn : ∀ s, IsPlace 0 w s → ∃ q, LiesOn s q
  liesOn_iff : ∀ s q q', IsPlace 0 w s → LiesOn s q → (LiesOn s q' ↔ D.SamePlace q q')
  corner : ∀ c, ∃ i o, w[piece c]? = some (.cross i o) ∧ (o = true ↔ slot c = 1 ∨ slot c = 3) ∧
    ∀ j : Fin 4, LiesOn (wordEndPlace (piece c)
      (![(false, i), (false, i + 1), (true, i + 1), (true, i)] j)) (.inl (c, slot c + j))
  exists_free : ∀ k, ∃ s, IsPlace 0 w s ∧ LiesOn s (.inr k)
  run : ∀ s t q, IsRun w s t → LiesOn s q → LiesOn t q
  joined : ∀ s, IsPlace 0 w s →
    (∃ l i o e, w[l]? = some (.cross i o) ∧ (e.2 = i ∨ e.2 = i + 1) ∧
      Relation.EqvGen (IsRun w) s (wordEndPlace l e)) ∨
    ∃ k, LiesOn s (.inr k) ∧
      ∀ t, IsPlace 0 w t → LiesOn t (.inr k) → Relation.EqvGen (IsRun w) s t

end FoamCat
