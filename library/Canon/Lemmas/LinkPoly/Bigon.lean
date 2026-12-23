/-
The Kauffman bracket is invariant under the second Reidemeister move.
-/
import Canon.Lemmas.LinkPoly.BigonStateSum
import Canon.Lemmas.LinkPoly.BracketStateSum
import Canon.Lemmas.LinkPoly.JonesBridge

/-!
# The Kauffman bracket and the second Reidemeister move

The sum over the sets of crossings of a diagram does not change when one strand is pushed over
another (`LinkPoly.stateSum_of_isOmega2`); this file states it for the Kauffman bracket.

* `LinkPoly.kauffmanBracket_of_addsBigon`, `LinkPoly.kauffmanBracket_of_isOmega2`: the bracket
  of two diagrams that differ by a second Reidemeister move.
* `LinkPoly.bracketAt_of_isOmega2`: the same for the state sum at a unit of any commutative ring.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- **Invariance under the second Reidemeister move.**  If `D'` is the diagram `D` with one strand
pushed over another, the two diagrams have the same Kauffman bracket. -/
theorem kauffmanBracket_of_addsBigon {D D' : PD} (h : D.AddsBigon D') :
    kauffmanBracket D' = kauffmanBracket D := by
  rw [kauffmanBracket_eq_stateSum, kauffmanBracket_eq_stateSum]
  exact stateSum_of_addsBigon h

/-- **Invariance under the second Reidemeister move.**  Two diagrams that differ by a move `Ω₂`
have the same Kauffman bracket. -/
theorem kauffmanBracket_of_isOmega2 {D D' : PD} (h : D.IsOmega2 D') :
    kauffmanBracket D' = kauffmanBracket D := by
  rw [kauffmanBracket_eq_stateSum, kauffmanBracket_eq_stateSum]
  exact stateSum_of_isOmega2 h

/-- The Kauffman state sum at a unit of any commutative ring is invariant under the second
Reidemeister move. -/
theorem bracketAt_of_isOmega2 {R : Type*} [CommRing R] (A : Rˣ) {D D' : PD}
    (h : D.IsOmega2 D') : bracketAt A D' = bracketAt A D := by
  rw [← eval₂_kauffmanBracket, ← eval₂_kauffmanBracket, kauffmanBracket_of_isOmega2 h]

end LinkPoly
