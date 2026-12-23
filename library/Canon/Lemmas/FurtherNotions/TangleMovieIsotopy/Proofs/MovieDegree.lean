/-
The degree of a movie of tangle diagrams from the surface of which it is the movie.
-/
import Canon.BarNatan.MovieMap.Proofs.Consequences
import Canon.BarNatan.MovieMap.Proofs.EulerRealized
import Canon.Lemmas.BarNatan.Assembly.PlacedDegree
import Canon.Lemmas.FurtherNotions.SurfaceMovie
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.CanEuler
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.CanMovies

/-!
# The degree of a movie of tangle diagrams

The degree of a cobordism between tangles is its Euler characteristic minus half the number of the
ends.  The degree of a movie of tangle diagrams is that of every surface of which it is the movie.

## Main result

* `FurtherNotions.two_mul_degree_eq`
-/

open Knot Set AlgebraicTopology
open scoped Manifold ContDiff

namespace BarNatan

/-- For link diagrams the degree of a movie is the sum of the Euler characteristics of its steps. -/
theorem Movie.degree_toTangle_eq {X Y : OrientedTangleDiagram []} (M : BarNatan.Movie X Y) :
    M.toTangle.degree = M.eulerDegree := by
  let := BarNatan.movieQuiver
  induction M with
  | nil => rfl
  | cons M σ ih =>
    cases σ using MovieStep.casesOn with
    | act _ σ =>
      change TangleMovie.degree (BarNatan.Movie.toTangle M) + _ = BarNatan.Movie.eulerDegree M + _
      rw [ih]
      cases σ <;> rfl
    | relabel => exact ih.trans (add_zero _).symm

end BarNatan

open BarNatan

namespace FurtherNotions

/-- **The degree of a movie of tangle diagrams** is the Euler characteristic of the cobordism
between tangles, a surface in a can over a disc, minus half the number of its ends on the rim.  This
holds for every surface of which the movie, placed into any surroundings, is the movie. -/
theorem two_mul_degree_eq {s : List Bool} {X Y : OrientedTangleDiagram s} {m : TangleMovie X Y}
    {E : TangleContext s []} {M : TangleMovie (E.fill X) (E.fill Y)} (hM : E.IsPlaced m M)
    {D : Set (EuclideanSpace ℝ (Fin 2))} {F₀ : Frame (E.fill X).toCode}
    {F₁ : Frame (E.fill Y).toCode} {C : Can D F₀.link F₁.link}
    (hC : C.HasMovie (innerCrossings E X) (innerCrossings E Y) M) :
    2 * m.degree = 2 * eulerCharacteristic C.carrier - (rim D F₀.link).ncard := by
  obtain ⟨⟨⟨g, rfl⟩, -⟩, -, -, -, M', S, J, rfl, hS, -, hCS⟩ := hC
  have hD := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).image g.continuous).isClosed
  rw [← hM.degree_eq, M'.degree_toTangle_eq,
    M'.eulerDegree_eq_eulerCharacteristic_of_represents F₀ J F₁ S
      (represents_iff_isMovieOf.2 ⟨S, .refl S, hS⟩), hCS.two_mul_eulerCharacteristic hD]
  ring

end FurtherNotions
