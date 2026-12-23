import Canon.Lemmas.Grid.ConstantTerms
import Canon.Lemmas.Grid.HalfTurn
import Canon.Lemmas.Grid.Transpose
import Canon.Published3.Grid.Multiplicity
import Canon.Published3.Grid.Symmetry

/-!
# Symmetries of grid diagrams and decorations of a rectangle

The lemmas on grid diagrams have a transpose, a half turn, and for a rectangle the exponents of its
monomial and the set of the columns whose `O` lies in it.  They are the official transpose, the
official transpose with the decorations exchanged, and the official multiplicities of the `O`s in
the chain of the rectangle.
-/

namespace Published3.Links.GridSymmetry

variable {n : ℕ} (G : Grid.Diagram n)

/-- The transpose of a grid diagram is the official one. -/
theorem transpose_eq : G.transpose = Published3.Grid.transpose G := rfl

/-- The half turn of a grid diagram is the official transpose with the roles of `O` and `X`
exchanged. -/
theorem halfTurn_eq : G.halfTurn = Published3.Grid.exchange (Published3.Grid.transpose G) := rfl

/-- The exponent of `U_i` in the monomial of a rectangle is the official multiplicity of the `O` of
the column `i` in the chain of the rectangle. -/
theorem oExponent_eq (r : Grid.RectB n) (i : Fin n) :
    (G.oExponent r i : ℤ) = Published3.Grid.oMultiplicity G r.chain i :=
  G.coe_oExponent r i

/-- A column belongs to the content of a rectangle exactly when its `O` has the official
multiplicity `1` in the chain of the rectangle; the multiplicity of the others is `0`. -/
theorem oMultiplicity_chain_eq_ite (r : Grid.RectB n) (i : Fin n) :
    Published3.Grid.oMultiplicity G r.chain i = if i ∈ G.rectContent r then 1 else 0 := by
  rw [← oExponent_eq, G.oExponent_apply_eq_ite]
  split_ifs <;> rfl

end Published3.Links.GridSymmetry
