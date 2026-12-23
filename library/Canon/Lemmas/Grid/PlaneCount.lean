/-
The Maslov and Alexander functions of a grid diagram by points of the plane.
-/
import Canon.Lemmas.Grid.LegacyGrading

/-!
# The Maslov and Alexander functions by points of the plane

The functions `Grid.Diagram.maslov` and `Grid.Diagram.alexander` count pairs of points with doubled
coordinates.  Here they are given by the points `(i, x i)` of a grid state `x` and by the centres of
the squares with a decoration, and by the count `J(A, B) = (I(A, B) + I(B, A)) / 2`.

See more: Manolescu, Ozsváth, Szabó and Thurston, *On combinatorial link Floer homology*,
formulas (1) and (2).

## Main results

* `Grid.Diagram.maslov_eq_countJ`: the Maslov function.
* `Grid.Diagram.alexander_eq_countJ`: the Alexander function.
-/

open Finset Grid.Legacy

namespace Grid.Diagram

variable {n : ℕ}

/-- The centres of the squares in the columns `s` with the decoration `σ`. -/
def centres (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) : Finset (ℚ × ℚ) :=
  s.image fun i : Fin n => (((i : ℕ) : ℚ) + 1 / 2, ((σ i : ℕ) : ℚ) + 1 / 2)

/-- **The Maslov function** is `M(x) = J(x, x) - 2 J(x, O) + J(O, O) + 1`. -/
theorem maslov_eq_countJ (G : Diagram n) (x : Equiv.Perm (Fin n)) :
    (G.maslov x : ℚ) = countJ (statePoints x) (statePoints x) -
      2 * countJ (statePoints x) (centres G.O univ) +
        countJ (centres G.O univ) (centres G.O univ) + 1 := by
  rw [statePoints_eq, centres, image_centre_eq, countJ_image_half, countJ_image_half,
    countJ_image_half, maslov, symPairCount, symPairCount, symPairCount]
  push_cast
  ring

/-- **The Alexander function** is `A_c(x) = J(x - (X + O) / 2, X_c - O_c) - (n_c - 1) / 2`. -/
theorem alexander_eq_countJ (G : Diagram n) (x : Equiv.Perm (Fin n)) (c : G.Component) :
    G.alexander x c = countJ (statePoints x) (centres G.X (G.columns c)) -
      countJ (statePoints x) (centres G.O (G.columns c)) -
        (countJ (centres G.X univ) (centres G.X (G.columns c)) -
          countJ (centres G.X univ) (centres G.O (G.columns c)) +
            countJ (centres G.O univ) (centres G.X (G.columns c)) -
              countJ (centres G.O univ) (centres G.O (G.columns c))) / 2 -
                ((G.columns c).card - 1) / 2 := by
  simp only [statePoints_eq, centres, image_centre_eq, countJ_image_half, alexander, numO]
  rw [Rat.mkRat_eq_div]
  push_cast
  ring

end Grid.Diagram
