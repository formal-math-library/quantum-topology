/-
Short closed local geodesics in the directions at the origin.
-/
import Canon.Lemmas.Geometry.CATZero.Radial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Short loops at the origin

In a space with a radial structure a short loop is a closed curve of points at distance `1` from
the origin, parametrised by the angle, of period less than `2 * π`, on which the angle is
locally that of the parameters. It is a closed local geodesic of the space of directions.

## Main definitions

* `Metric.RadialStructure.IsShortLoop θ ζ`: `ζ` is a short loop of period `2 * θ`.

## Main results

* `Metric.RadialStructure.IsShortLoop.dist_eq`: near each parameter the distances are chords.
-/

open Set

namespace Metric.RadialStructure

variable {X : Type*} [PseudoMetricSpace X] (R : RadialStructure X)

/-- A closed curve of unit points of period `2 * θ < 2 * π` along which the products of nearby
points are the cosines of the differences of the parameters. -/
structure IsShortLoop (θ : ℝ) (ζ : ℝ → X) : Prop where
  pos : 0 < θ
  lt_pi : θ < Real.pi
  periodic : ∀ t, ζ (t + 2 * θ) = ζ t
  norm_eq_one : ∀ t, dist R.origin (ζ t) = 1
  inner_eq : ∀ t, ∃ δ > 0, ∀ u ∈ ball t δ, ∀ w ∈ ball t δ,
    R.inner (ζ u) (ζ w) = Real.cos (u - w)

variable {R} {θ : ℝ} {ζ : ℝ → X}

/-- Near each parameter the squared distances along a short loop are those of chords. -/
theorem IsShortLoop.dist_eq (h : R.IsShortLoop θ ζ) (t : ℝ) :
    ∃ δ > 0, ∀ u ∈ ball t δ, ∀ w ∈ ball t δ,
      dist (ζ u) (ζ w) ^ 2 = 2 - 2 * Real.cos (u - w) := by
  obtain ⟨δ, hδ, hloc⟩ := h.inner_eq t
  refine ⟨δ, hδ, fun u hu w hw => ?_⟩
  rw [R.sq_dist_eq, h.norm_eq_one, h.norm_eq_one, hloc u hu w hw]
  ring

end Metric.RadialStructure
