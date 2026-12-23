/-
The degree of a movie of link diagrams and the Euler characteristics of its steps.
-/
import Canon.Published.LinkMovie.MoveEuler
import Canon.Published3.Knot.MovieDegree

/-!
# The degree of a movie and the Euler characteristics of its steps

## Main statements

* `Published3.movieDegree_snoc`: a further step changes the degree of a movie by the Euler
  characteristic of the elementary cobordism of its kind.
-/

open Diagram Knot Published.LinkMovie

namespace Published3

/-- The number by which a step of the given kind changes the degree of a movie is the Euler
characteristic of its elementary cobordism. -/
theorem stepEulerCharacteristic_eq (k : MoveKind) :
    KhovanovRozansky.stepEulerCharacteristic k = moveEuler k := by
  cases k <;> rfl

/-- A further step changes the degree of a movie by the Euler characteristic of its elementary
cobordism. -/
theorem movieDegree_snoc {X Y Z : Σ P : PD, P.Orientation} (m : Movie X Y) (s : MovieStep Y Z) :
    movieDegree (m.snoc s) = movieDegree m + moveEuler s.kind :=
  congrArg (movieDegree m + ·) (stepEulerCharacteristic_eq s.kind)

end Published3
