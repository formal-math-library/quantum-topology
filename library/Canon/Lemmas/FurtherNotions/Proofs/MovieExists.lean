/-
Every link cobordism is isotopic to one with a movie.
-/
import Canon.Bridge.Proofs.KhovanovRozansky.MovieExistence
import Canon.FurtherNotions.SurfaceMovie

/-!
# Every link cobordism has a movie

## Main results

* `FurtherNotions.exists_isMovieOf`: an isotopy brings every link cobordism into generic position.
-/

open Knot

namespace FurtherNotions

/-- **Every link cobordism can be seen as a movie**: between frames `F₀` and `F₁` it is isotopic,
relative to the boundary, to one that has a movie from `F₀` to `F₁`. -/
theorem exists_isMovieOf {X Z : Σ P : Diagram.PD, P.Orientation} (F₀ : Frame X) (F₁ : Frame Z)
    (S : LinkCobordism F₀.link F₁.link) :
    ∃ (m : Movie X Z) (J : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Frame Y))
      (S' : LinkCobordism F₀.link F₁.link), S.IsotopicB S' ∧ IsMovieOf m F₀ J F₁ S' :=
  Movie.exists_represents F₀ F₁ S

end FurtherNotions
