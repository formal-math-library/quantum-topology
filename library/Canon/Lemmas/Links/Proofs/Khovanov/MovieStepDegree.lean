import Canon.Other.Proofs.LinkHomology.Khovanov.Movie
import Canon.Published.LinkMovie.MoveEuler

/-!
# The degree of a step of a movie

The steps of a movie of link diagrams, `Canon.LinkHomology.MovieStep`, fall into the five kinds of
`Knot.MoveKind`. The quantum degree of the map of a step on Khovanov homology is the Euler
characteristic of the elementary cobordism of that kind.

## Main results

* `Published.Links.MovieStep.kind`: the kind of a step.
* `Published.Links.MovieStep.degree_eq_moveEuler`: the degree of a step is the Euler characteristic
  at its kind.
* `Published.Links.MovieStep.degree_eq_sum_moveEuler`: the degree of a movie is the sum of the Euler
  characteristics at the kinds of its steps.
-/

open Canon Canon.LinkHomology

namespace Published.Links.MovieStep

/-- The kind of a step of a movie: a relabelling comes from an isotopy of the plane, a Reidemeister
move and its inverse are Reidemeister moves, and a birth, a death and a saddle are what they are
called. -/
def kind {D D' : LinkDiagram} : LinkHomology.MovieStep D D' → Knot.MoveKind
  | .relabel _ => .isotopy
  | .move _ | .unmove _ => .reidemeister
  | .birth _ => .birth
  | .death _ => .death
  | .saddle _ _ => .saddle

/-- **The degree of a step is an Euler characteristic.** The quantum degree of a step of a movie,
`Canon.LinkHomology.MovieStep.degree`, is the Euler characteristic `Published.LinkMovie.moveEuler`
of the elementary cobordism of its kind. -/
theorem degree_eq_moveEuler {D D' : LinkDiagram} (s : LinkHomology.MovieStep D D') :
    s.degree = LinkMovie.moveEuler (kind s) := by
  cases s <;> rfl

/-- The kinds of the steps of a movie, the last step first. -/
def kinds {L₀ L₁ : Canon.Link} {T : LinkCobordism L₀ L₁} : ∀ {D : LinkDiagram} {L : Canon.Link}
    {a : ℝ} {V : D.Drawing L} {D' : LinkDiagram} {L' : Canon.Link} {b : ℝ} {V' : D'.Drawing L'},
    Movie T a V b V' → List Knot.MoveKind
  | _, _, _, _, _, _, _, _, .nil _ => []
  | _, _, _, _, _, _, _, _, .cons init step _ _ _ => kind step :: kinds init

/-- The degree of a movie, `Canon.LinkHomology.Movie.degree`, is the sum of the Euler
characteristics `Published.LinkMovie.moveEuler` at the kinds of its steps. -/
theorem degree_eq_sum_moveEuler {L₀ L₁ : Canon.Link} {T : LinkCobordism L₀ L₁} {D : LinkDiagram}
    {L : Canon.Link} {a : ℝ} {V : D.Drawing L} {D' : LinkDiagram} {L' : Canon.Link} {b : ℝ}
    {V' : D'.Drawing L'} (m : Movie T a V b V') :
    m.degree = ((kinds m).map LinkMovie.moveEuler).sum := by
  induction m with
  | nil V => simp [Movie.degree, kinds]
  | cons init step lt h h' ih =>
    rw [Movie.degree, kinds, List.map_cons, List.sum_cons, ih, degree_eq_moveEuler, add_comm]

end Published.Links.MovieStep
