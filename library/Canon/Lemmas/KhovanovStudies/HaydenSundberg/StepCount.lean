/-
The number of steps of one kind in a movie of a link cobordism.
-/
import Canon.Knot.Movie

/-!
# Counting the steps of a movie

The steps of one kind in a movie add up along composition.  Births minus saddles plus deaths is
the Euler characteristic of a cobordism that the movie presents, so these counts are what the
tests of the discs given by band moves compare.

## Main results

* `KhovanovStudies.HaydenSundberg.stepCount_comp`: the counts add up.

This file contains lemmas and auxiliary definitions only.
-/

open Knot

noncomputable section

namespace KhovanovStudies.HaydenSundberg

/-- The number of steps of the kind `k` in a movie. -/
def stepCount (k : MoveKind) :
    {X Y : Σ P : Diagram.PD, P.Orientation} → Knot.Movie X Y → ℕ
  | _, _, @Quiver.Path.nil _ movieQuiver _ => 0
  | _, _, @Quiver.Path.cons _ movieQuiver _ _ _ m s => stepCount k m + if s.kind = k then 1 else 0

variable {X Y Z : Σ P : Diagram.PD, P.Orientation} (k : MoveKind)

/-- A single frame has no step. -/
theorem stepCount_nil : stepCount k (Movie.nil X) = 0 := by
  rw [stepCount]

/-- One more step adds one to the count of its kind. -/
theorem stepCount_snoc (m : Knot.Movie X Y) (s : MovieStep Y Z) :
    stepCount k (m.snoc s) = stepCount k m + if s.kind = k then 1 else 0 := by
  rw [stepCount]

/-- The counts of a movie followed by another add up. -/
theorem stepCount_comp (m : Knot.Movie X Y) : ∀ {Z} (m' : Knot.Movie Y Z),
    stepCount k (@Quiver.Path.comp _ movieQuiver _ _ _ m m') = stepCount k m + stepCount k m'
  | _, @Quiver.Path.nil _ movieQuiver _ => by
    show stepCount k m = stepCount k m + stepCount k (Movie.nil Y)
    rw [stepCount_nil, add_zero]
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ m' s => by
    show stepCount k (Movie.snoc (@Quiver.Path.comp _ movieQuiver _ _ _ m m') s) = _
    rw [stepCount_snoc, stepCount_comp m m', stepCount_snoc, add_assoc]

end KhovanovStudies.HaydenSundberg
