/-
Branched developing maps and their ends.
-/
import Canon.Lemmas.Hyperbolic.InfiniteCone.Interp
import Canon.Lemmas.Geometry.Metric.HypConvex.Global
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Branched developing maps

The completion `X` of the universal cover of a hyperbolic manifold with a cone metric comes with a
developing map to hyperbolic space, a local isometry outside the singular set.  An end is an axis or
a horoball `K` with the isometry `m` of its meridian; the hyperbolic sine of half the displacement
of the holonomy of `m` at distance `r` from `K` is `outer · eʳ - inner · e⁻ʳ`.

## Main definitions

* `Hyperbolic.Branched.IsDeveloping`.
* `Hyperbolic.Branched.EndData`, `EndData.profile`, `EndData.radius`, `Hyperbolic.Branched.IsEnd`.
-/

open Real Set Metric
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic.Branched

variable {X : Type*} [MetricSpace X]

/-- `D` is a branched developing map with singular set `Sing`. -/
structure IsDeveloping (D : X → UpperHalfSpace) (Sing : Set X) : Prop where
  lipschitz : LipschitzWith 1 D
  isClosed_sing : IsClosed Sing
  chart : ∀ x ∉ Sing, ∃ ε > 0, ball x ε ⊆ Singᶜ ∧
    (∀ p ∈ ball x ε, ∀ q ∈ ball x ε, dist (D p) (D q) = dist p q) ∧
      D '' ball x ε = ball (D x) ε

/-- The data of an end: its axis or horoball, its meridian, the holonomy of the meridian and the
two coefficients of its displacement. -/
structure EndData (X : Type*) [MetricSpace X] where
  /-- The axis or horoball. -/
  carrier : Set X
  /-- The meridian. -/
  mer : X ≃ᵢ X
  /-- The holonomy of the meridian. -/
  hol : SL(2, ℂ)
  /-- The coefficient of `eʳ` in the displacement. -/
  outer : ℝ
  /-- The coefficient of `-e⁻ʳ` in the displacement. -/
  inner : ℝ

namespace EndData

variable (E : EndData X)

/-- The hyperbolic sine of half the displacement at distance `r`. -/
def profile (r : ℝ) : ℝ := E.outer * exp r - E.inner * exp (-r)

/-- The distance at which the profile has the value `t`. -/
def radius (t : ℝ) : ℝ := log ((t + √(t ^ 2 + 4 * E.outer * E.inner)) / (2 * E.outer))

end EndData

/-- `E` is an end of the branched developing map `D`. -/
structure IsEnd (D : X → UpperHalfSpace) (Sing : Set X) (E : EndData X) : Prop where
  nonempty : E.carrier.Nonempty
  isClosed : IsClosed E.carrier
  convex : ∀ {c p q}, HypConvex.IsSegment c p q → p ∈ E.carrier → q ∈ E.carrier →
    MapsTo c (Icc 0 1) E.carrier
  isometric : ∀ p ∈ E.carrier, ∀ q ∈ E.carrier, dist (D p) (D q) = dist p q
  mer_image : E.mer '' E.carrier = E.carrier
  equivariant : ∀ x, D (E.mer x) = E.hol • D x
  inner_nonneg : 0 ≤ E.inner
  inner_le : E.inner ≤ E.outer
  outer_pos : 0 < E.outer
  hol_trace : (E.hol : Matrix (Fin 2) (Fin 2) ℂ).trace = (2 * √(1 - 4 * E.outer * E.inner) : ℝ)
  disjoint_or : Disjoint E.carrier Sing ∨ E.inner = E.outer
  displacement : ∀ u, u ∉ D '' E.carrier →
    sinh (dist u (E.hol • u) / 2) = E.profile (infDist u (D '' E.carrier))
  displacement_mem : ∀ u ∈ D '' E.carrier, sinh (dist u (E.hol • u) / 2) ≤ E.outer - E.inner
  near : ∀ a ∈ E.carrier, ∃ ε > 0, ∀ x ∈ ball a ε,
    infDist x E.carrier = infDist (D x) (D '' E.carrier) ∧
      dist x (E.mer x) = dist (D x) (E.hol • D x)

namespace EndData

variable {E : EndData X} (hA : 0 < E.outer) (hB : 0 ≤ E.inner)
include hA hB

/-- The profile is strictly increasing. -/
theorem strictMono_profile : StrictMono E.profile := fun r s h => by
  have h1 := mul_lt_mul_of_pos_left (exp_lt_exp.2 h) hA
  have h2 := mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg h.le)) hB
  simp only [profile]
  linarith

/-- The radius inverts the profile on the positive numbers. -/
theorem profile_radius {t : ℝ} (ht : 0 < t) : E.profile (E.radius t) = t := by
  set s := √(t ^ 2 + 4 * E.outer * E.inner) with hs
  have hp : 0 ≤ 4 * E.outer * E.inner := mul_nonneg (by positivity) hB
  have hs0 : 0 < t + s := by linarith [sqrt_nonneg (t ^ 2 + 4 * E.outer * E.inner)]
  have he : exp (E.radius t) = (t + s) / (2 * E.outer) := exp_log (div_pos hs0 (by positivity))
  rw [profile, exp_neg, he, inv_div]
  field_simp
  linear_combination (sq_sqrt (by positivity : 0 ≤ t ^ 2 + 4 * E.outer * E.inner))

end EndData

end Hyperbolic.Branched
