/-
Finiteness and decidability for the rectangles of `Canon/Topology/Knot/Grid/Grading.lean`.
-/
import Canon.Topology.Knot.Grid.Grading
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# The rectangles of a grid can be enumerated

A rectangle of the toroidal grid of grid number `n` is given by its four bounding circles, so the
rectangles form a finite type with decidable equality, and the conditions that a rectangle
connects two generators or is empty can be decided. Statements about the rectangles and the
empty rectangles of a grid of a given small grid number are then decided by enumeration.
-/

namespace Grid

namespace Legacy

variable {n : ℕ}

/-- A rectangle is given by its four bounding circles: two different vertical circles and two
different horizontal circles. -/
def rectangleEquiv (n : ℕ) :
    Rectangle n ≃ {p : (Fin n × Fin n) × (Fin n × Fin n) // p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.2.2} where
  toFun r := ⟨((r.left, r.right), (r.bottom, r.top)), r.left_ne_right, r.bottom_ne_top⟩
  invFun p := ⟨p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The rectangles of a grid form a finite type. -/
instance instFintypeRectangle (n : ℕ) : Fintype (Rectangle n) :=
  Fintype.ofEquiv _ (rectangleEquiv n).symm

/-- Equality of rectangles is decidable. -/
instance instDecidableEqRectangle (n : ℕ) : DecidableEq (Rectangle n) :=
  (rectangleEquiv n).injective.decidableEq

/-- Whether an intersection point lies in the interior of a rectangle is decidable. -/
instance instDecidableIsInterior (r : Rectangle n) (i j : Fin n) : Decidable (r.IsInterior i j) := by
  delta Rectangle.IsInterior
  infer_instance

/-- Whether a rectangle connects two generators is decidable. -/
instance instDecidableConnects (r : Rectangle n) (x y : Equiv.Perm (Fin n)) :
    Decidable (r.Connects x y) := by
  delta Rectangle.Connects
  infer_instance

/-- Whether a rectangle is empty for a generator is decidable. -/
instance instDecidableIsEmptyFor (r : Rectangle n) (x : Equiv.Perm (Fin n)) :
    Decidable (r.IsEmptyFor x) := by
  delta Rectangle.IsEmptyFor
  infer_instance

end Legacy

end Grid
