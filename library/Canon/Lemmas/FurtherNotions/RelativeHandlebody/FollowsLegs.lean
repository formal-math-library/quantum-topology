/-
Framed links whose cores follow the legs of the standard form.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Drawn
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Standard

/-!
# Cores that follow the legs

Before a framed link in the front boundary is brought to the standard form, it is arranged that its
cores follow the legs of the standard form, and that the rest is drawn in a box between them.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Region.FollowsLegs`
-/

open EuclideanSpace

namespace FurtherNotions.RelativeHandlebody

/-- The cores of the bands `b` **follow the legs** of the standard form with `m` standing 1-handles
in a front face of height `h`, the legs being prolonged vertically to the distance `11 / 10` from
the floor and the ceiling: every point of the middle lines of the legs is a point of a core; on the
prolonged legs the framing points to the viewer, up to tangent vectors; and all other points of the
cores lie in a box of width `w`. -/
structure Region.FollowsLegs (R : Region) (s m t : ℕ) (k : ℕ → ℕ) (h w : ℝ) {n : ℕ}
    (b : Fin n → ℝ × ℝ → R.Front) : Prop where
  exists_core : ∀ p ∈ R.outside, p ∈ lowerLegs s m k 0 ∪ upperLegs t h 0 →
    ∃ i u, p ∈ R.trace {b i (u, 0)}
  of_isFrame : ∀ p τ ν, R.IsFrame id b p τ ν →
    (p 2 ≤ 11 / 10 ∧ !₂[p 0, p 1, min (p 2) 1] ∈ lowerLegs s m k 0 ∧
      ∃ x y : ℝ, 0 < y ∧ ν = x • τ - single 1 y) ∨
    (h - 11 / 10 ≤ p 2 ∧ !₂[p 0, p 1, max (p 2) (h - 1)] ∈ upperLegs t h 0 ∧
      ∃ x y : ℝ, 0 < y ∧ ν = x • τ - single 1 y) ∨
    0 < p 0 ∧ p 0 < w ∧ |p 1| < 1 ∧ 11 / 10 < p 2 ∧ p 2 < h - 11 / 10

end FurtherNotions.RelativeHandlebody
