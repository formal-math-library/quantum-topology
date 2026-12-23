/-
The movie of a link cobordism, step by step.
-/
import Canon.FurtherNotions.SurfaceMovie

/-!
# The movie of a surface, step by step

## Main results

* `FurtherNotions.isMovieOf_nil`, `FurtherNotions.isMovieOf_single`, `FurtherNotions.isMovieOf_snoc_snoc`: the
  surfaces with a movie without steps, with one step, and with one more step.
* `FurtherNotions.represents_iff_isMovieOf`: a movie presents the surfaces that are isotopic to one of which
  it is the movie.
-/

open Knot

namespace FurtherNotions

variable {W X Y Z : Σ P : Diagram.PD, P.Orientation}

/-- The movie without a step is the movie of the product of a link with the times. -/
theorem isMovieOf_nil (F₀ F₁ : Frame X) (J : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Frame Y))
    (S : LinkCobordism F₀.link F₁.link) : IsMovieOf (Movie.nil X) F₀ J F₁ S ↔
      J = [] ∧ ∃ h : F₀ = F₁, S = h ▸ LinkCobordism.cylinder F₀.link := by
  simp only [IsMovieOf, Movie.IsCutExactly]

/-- A movie of one step is the movie of the pieces of this step. -/
theorem isMovieOf_single (s : MovieStep X Y) (F₀ : Frame X)
    (J : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Frame Y)) (F₁ : Frame Y)
    (S : LinkCobordism F₀.link F₁.link) :
    IsMovieOf ((Movie.nil X).snoc s) F₀ J F₁ S ↔ J = [] ∧ s.IsPiece F₀ F₁ S := by
  simp only [IsMovieOf, Movie.IsCutExactly]

/-- One more step adds a piece of this step. -/
theorem isMovieOf_snoc_snoc (m : Movie W X) (s' : MovieStep X Y) (s : MovieStep Y Z) (F₀ : Frame W)
    (J : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Frame Y)) (F₁ : Frame Z)
    (S : LinkCobordism F₀.link F₁.link) : IsMovieOf ((m.snoc s').snoc s) F₀ J F₁ S ↔
      ∃ (J' : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Frame Y)) (G : Frame Y)
        (S₁ : LinkCobordism F₀.link G.link) (E : LinkCobordism G.link F₁.link),
        J = J' ++ [⟨Y, G⟩] ∧ IsMovieOf (m.snoc s') F₀ J' G S₁ ∧ s.IsPiece G F₁ E ∧
          S = S₁.stack E := by
  simp only [IsMovieOf, Movie.IsCutExactly]

/-- A movie presents a surface exactly if it is the movie of an isotopic surface. -/
theorem represents_iff_isMovieOf {m : Movie X Z} {F₀ : Frame X}
    {J : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Frame Y)} {F₁ : Frame Z}
    {S : LinkCobordism F₀.link F₁.link} : m.Represents F₀ J F₁ S ↔
      ∃ S' : LinkCobordism F₀.link F₁.link, S.IsotopicB S' ∧ IsMovieOf m F₀ J F₁ S' :=
  Iff.rfl

end FurtherNotions
