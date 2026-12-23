import Canon.Lemmas.Diagram.FlipTriangle
import Canon.Lemmas.LinkPoly.TriangleStateSum
import Canon.Lemmas.LinkPoly.BracketStateSum
import Canon.Lemmas.LinkPoly.Iso

/-!
# The Kauffman bracket and the third Reidemeister move

The Kauffman bracket of a diagram does not change when a strand is moved across a triangular
face whose three strands lie in three layers.  The count of the circles of the states, and the
resulting identity of state sums, is `LinkPoly.stateSum_flipTriangle` in
`Canon.Lemmas.LinkPoly.TriangleStateSum`; this file states it for the bracket and for the
relations of `Canon.Diagram.Reidemeister`.

* `LinkPoly.kauffmanBracket_flipTriangle`, `LinkPoly.kauffmanBracket_eq_of_flipsTriangle`,
  `LinkPoly.kauffmanBracket_eq_of_isOmega3`,
  `LinkPoly.kauffmanBracket_eq_of_isOrientedMove_triangle`: the Kauffman bracket is invariant
  under the third Reidemeister move.
-/

namespace LinkPoly

open Diagram

variable {D : PD} {a b c : D.Dart}

/-- **Invariance under the third Reidemeister move.**  Moving a strand across a triangular face
whose three strands lie in three layers does not change the Kauffman bracket. -/
theorem kauffmanBracket_flipTriangle (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    (hov : ¬(D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c)) :
    kauffmanBracket (D.flipTriangle a b c) = kauffmanBracket D := by
  rw [kauffmanBracket_eq_stateSum, kauffmanBracket_eq_stateSum]
  exact stateSum_flipTriangle hab hbc hac h₁ h₂ h₃ hov

/-- The Kauffman bracket of a diagram and of the diagram obtained by moving a strand across a
triangle agree. -/
theorem kauffmanBracket_eq_of_flipsTriangle {D D' : PD} (h : D.FlipsTriangle D') :
    kauffmanBracket D = kauffmanBracket D' := by
  obtain ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, hov, hiso⟩ := PD.flipsTriangle_iff.1 h
  rw [← kauffmanBracket_eq_of_iso hiso, kauffmanBracket_flipTriangle hab hbc hac h₁ h₂ h₃ hov]

/-- The Kauffman bracket is invariant under the third Reidemeister move `Ω₃`. -/
theorem kauffmanBracket_eq_of_isOmega3 {D D' : PD} (h : D.IsOmega3 D') :
    kauffmanBracket D = kauffmanBracket D' :=
  h.elim kauffmanBracket_eq_of_flipsTriangle fun h' => (kauffmanBracket_eq_of_flipsTriangle h').symm

/-- The Kauffman bracket is invariant under the third Reidemeister move between oriented
diagrams, whatever the directions of the three strands are. -/
theorem kauffmanBracket_eq_of_isOrientedMove_triangle {τ : Bool × Bool × Bool}
    {X Y : Σ D : PD, D.Orientation} (h : PD.IsOrientedMove (.inr (.inr τ)) X Y) :
    kauffmanBracket Y.1 = kauffmanBracket X.1 := by
  obtain ⟨tm, tb, mb⟩ := τ
  obtain ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, hoa, hoc, -, -, -, hl, e, r, he, hover, -⟩ :=
    PD.flipsOrientedTriangle_iff.1 h
  have hov : ¬(X.1.isOver a = X.1.isOver b ∧ X.1.isOver b = X.1.isOver c) := by
    rintro ⟨e₁, e₂⟩
    rw [← e₁, hoa, hoc] at e₂
    exact Bool.noConfusion e₂
  exact (kauffmanBracket_eq_of_iso ⟨hl, e, r, he, hover⟩).symm.trans
    (kauffmanBracket_flipTriangle hab hbc hac h₁ h₂ h₃ hov)

end LinkPoly
