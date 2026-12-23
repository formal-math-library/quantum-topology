/-
Families of knots and points whose degenerate chords are simple folds.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Jet

/-!
# Simple folds

In a generic family of knots a pair of chords is born or dies at isolated times.  There the chord is
a simple fold of the family, and near its ends the knot is curved along the chord.

## Main definitions

* `KnotContact.HasSimpleFolds F P t`: at the time `t` all degenerate chords of a family of knots
  with a point are simple folds.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- At the time `t` the point of a family is off the knot, and the degenerate chords between points
of the knot, and between the knot and the point, are simple folds: the time and the parameters are a
regular zero of the equations for a degenerate chord. -/
structure HasSimpleFolds (F : ℝ → SpaceKnot) (P : ℝ → Space) (t : ℝ) : Prop where
  /-- The point is off the knot. -/
  notMem : ∀ s, F t 0 s ≠ P t
  /-- A degenerate chord of the knot is a regular zero. -/
  injective_chord : ∀ s₁ s₂, F t 0 s₁ ≠ F t 0 s₂ →
    chordMap (jet (F t 0) s₁, jet (F t 0) s₂) = 0 → Function.Injective (fderiv ℝ
      (fun x : ℝ × ℝ × ℝ => chordMap (jet (F x.1 0) x.2.1, jet (F x.1 0) x.2.2)) (t, s₁, s₂))
  /-- At the ends of a degenerate chord the knot is curved along the chord. -/
  inner_ne_zero : ∀ s₁ s₂, F t 0 s₁ ≠ F t 0 s₂ →
    chordMap (jet (F t 0) s₁, jet (F t 0) s₂) = 0 →
      ⟪F t 0 s₁ - F t 0 s₂, deriv (deriv (F t 0)) s₁⟫ ≠ 0
  /-- A degenerate chord to the point is a regular zero. -/
  injective_foot : ∀ s, footMap (jet (F t 0) s, P t) = 0 → Function.Injective
    (fderiv ℝ (fun x : ℝ × ℝ => footMap (jet (F x.1 0) x.2, P x.1)) (t, s))

end KnotContact

end
