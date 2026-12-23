/-
A square circle of thickness two as an example of a web.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SquareCircle

/-!
# A thick square circle

* `GlFoam.Witness.thickCircle`: the circle of thickness two along the sides of the unit square.
-/

namespace GlFoam.Witness

/-- The circle of thickness two along the sides of the unit square, anticlockwise. -/
noncomputable def thickCircle : PlaneWeb :=
  { squareCircle with
    thickness := fun _ => 2
    thickness_pos := fun _ => Nat.two_pos
    flow := fun p => by
      have h := squareCircle.flow p
      simp only [squareCircle, Finset.sum_const, smul_eq_mul] at h ⊢
      omega }

end GlFoam.Witness
