/-
The Kauffman bracket of diagrams joined by Reidemeister moves.
-/
import Canon.Diagram.ReidemeisterEquivalence
import Canon.Lemmas.StateSum.UnitMultiple
import Canon.Lemmas.LinkPoly.Curl
import Canon.Lemmas.LinkPoly.Bigon
import Canon.Lemmas.LinkPoly.BracketTriangle
import Canon.Lemmas.LinkPoly.TwoCurls

/-!
# The Kauffman bracket under Reidemeister moves

The Kauffman bracket of a diagram is not an invariant of its link: a curl multiplies it by
`-A ^ 3` or by `-A ^ (-3)`.  The second and the third move and relabellings leave it unchanged,
so along any sequence of moves the bracket changes by a factor `± A ^ k` only.  No orientation
and no planarity of the codes is needed for this.

* `LinkPoly.unitMultiple_kauffmanBracket_of_isReidemeisterMove`: one move.
* `LinkPoly.unitMultiple_kauffmanBracket_of_reidemeisterEquivalent`: a sequence of relabellings
  and moves.
* `LinkPoly.exists_kauffmanBracket_eq_of_reidemeisterEquivalent`: the same, with the factor
  written out.

Two curls of opposite signs on one arc cancel each other's factor, so the bracket itself is an
invariant of framed links:

* `LinkPoly.kauffmanBracket_of_addsTwoCurls`, `LinkPoly.kauffmanBracket_of_isFOmega1`: the framed
  first move `FΩ₁`.
* `LinkPoly.kauffmanBracket_eq_of_framedReidemeisterEquivalent`,
  `LinkPoly.bracketAt_eq_of_framedReidemeisterEquivalent`: a sequence of relabellings and framed
  moves.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- One Reidemeister move changes the Kauffman bracket by a factor `± A ^ k`. -/
theorem unitMultiple_kauffmanBracket_of_isReidemeisterMove {D D' : PD}
    (h : D.IsReidemeisterMove D') :
    StateSum.UnitMultiple (kauffmanBracket D) (kauffmanBracket D') := by
  rcases h with h | h | h
  · rcases kauffmanBracket_of_isOmega1 h with h1 | h1
    · exact StateSum.UnitMultiple.of_eq_neg_T_mul 3 h1
    · exact StateSum.UnitMultiple.of_eq_neg_T_mul (-3) h1
  · exact StateSum.UnitMultiple.of_eq (kauffmanBracket_of_isOmega2 h)
  · exact StateSum.UnitMultiple.of_eq (kauffmanBracket_eq_of_isOmega3 h).symm

/-- **The bracket is an invariant up to units.**  If a diagram is carried to another by a finite
sequence of relabellings and Reidemeister moves, the Kauffman bracket of the second is the
bracket of the first times a factor `± A ^ k`. -/
theorem unitMultiple_kauffmanBracket_of_reidemeisterEquivalent {D D' : PD}
    (h : D.ReidemeisterEquivalent D') :
    StateSum.UnitMultiple (kauffmanBracket D) (kauffmanBracket D') := by
  induction h with
  | refl => exact StateSum.UnitMultiple.refl _
  | tail _ hstep ih =>
    refine ih.trans ?_
    rcases hstep with hiso | hmove
    · exact StateSum.UnitMultiple.of_eq (kauffmanBracket_eq_of_iso hiso).symm
    · exact unitMultiple_kauffmanBracket_of_isReidemeisterMove hmove

/-- If a diagram is carried to another by a finite sequence of relabellings and Reidemeister
moves, then for some integer `k` the Kauffman bracket of the second is `A ^ k` or `-A ^ k` times
the bracket of the first. -/
theorem exists_kauffmanBracket_eq_of_reidemeisterEquivalent {D D' : PD}
    (h : D.ReidemeisterEquivalent D') :
    ∃ k : ℤ, kauffmanBracket D' = T k * kauffmanBracket D ∨
      kauffmanBracket D' = -(T k * kauffmanBracket D) :=
  unitMultiple_kauffmanBracket_of_reidemeisterEquivalent h

/-! ### Framed moves -/

/-- **Two curls of opposite signs do not change the bracket.**  If `D'` is `D` with two curls
added one after the other on one arc, on the same side and with crossings of opposite signs, the
two diagrams have the same Kauffman bracket. -/
theorem kauffmanBracket_of_addsTwoCurls {D D' : PD} (h : D.AddsTwoCurls D') :
    kauffmanBracket D' = kauffmanBracket D := by
  rw [kauffmanBracket_eq_stateSum, kauffmanBracket_eq_stateSum]
  exact stateSum_of_addsTwoCurls h

/-- **Invariance under the framed first Reidemeister move.**  Two diagrams that differ by the
move `FΩ₁` have the same Kauffman bracket. -/
theorem kauffmanBracket_of_isFOmega1 {D D' : PD} (h : D.IsFOmega1 D') :
    kauffmanBracket D' = kauffmanBracket D := by
  rw [kauffmanBracket_eq_stateSum, kauffmanBracket_eq_stateSum]
  exact stateSum_of_isFOmega1 h

/-- **The bracket is an invariant of framed links.**  If a diagram is carried to another by a
finite sequence of relabellings, framed first moves `FΩ₁`, and second and third Reidemeister
moves, the two diagrams have the same Kauffman bracket. -/
theorem kauffmanBracket_eq_of_framedReidemeisterEquivalent {D D' : PD}
    (h : D.FramedReidemeisterEquivalent D') : kauffmanBracket D' = kauffmanBracket D := by
  rw [kauffmanBracket_eq_stateSum, kauffmanBracket_eq_stateSum]
  exact stateSum_of_framedReidemeisterEquivalent h

/-- The Kauffman state sum at a unit of any commutative ring is the same for two diagrams joined
by a finite sequence of relabellings and framed moves. -/
theorem bracketAt_eq_of_framedReidemeisterEquivalent {R : Type*} [CommRing R] (A : Rˣ)
    {D D' : PD} (h : D.FramedReidemeisterEquivalent D') : bracketAt A D' = bracketAt A D := by
  rw [← eval₂_kauffmanBracket, ← eval₂_kauffmanBracket,
    kauffmanBracket_eq_of_framedReidemeisterEquivalent h]

end LinkPoly
