/-
Families of knots in the proof that the Kontsevich integral is invariant: the vocabulary.
-/
import Canon.Kontsevich.Normalized
import Canon.Knot.FiniteType

/-!
# Families of knots for the invariance of the Kontsevich integral

The proof that the final Kontsevich integral is an isotopy invariant follows a knot along a
generic isotopy: the integral is constant while the knot stays a Morse knot, and it is multiplied
by a fixed series when a pair of critical points of the height is born.  This file fixes the
vocabulary of that proof.

## Main definitions

* `Kontsevich.Knot3`: knots in `ℝ³`.
* `Kontsevich.Invariance.IsSmoothFamily`: a family of knots that is jointly smooth.
* `Kontsevich.Invariance.HasDistinctCriticalValues`: the critical points of the height lie on
  pairwise different levels.
* `Kontsevich.Invariance.IsBirthDeathAt`: a simple birth or death of a pair of critical points.
* `Kontsevich.Invariance.birthSign`: the sign that tells on which side of the time of a birth
  the pair of critical points exists.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Kontsevich

/-- Knots in `ℝ³`: links with one component. -/
abbrev Knot3 := Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1

namespace Invariance

/-- A family `F u` of knots in `ℝ³` that is smooth in the time `u` and the parameter of the
circle jointly. -/
def IsSmoothFamily (F : ℝ → Knot3) : Prop :=
  ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 0 p.2

/-- The critical points of the height on the knot `K` lie on pairwise different levels: two
critical parameters with the same height are the same point of the circle. -/
def HasDistinctCriticalValues (K : Knot3) : Prop :=
  ∀ s s' : ℝ, deriv (K.height 0) s = 0 → deriv (K.height 0) s' = 0 →
    K.height 0 s = K.height 0 s' → ∃ k : ℤ, s - s' = k * (2 * Real.pi)

/-- The family `F` of knots has a simple birth or death of a pair of critical points of the
height at the time `e` and the parameter `s₀`: at `s₀` the height of `F e` has a critical point
with vanishing second and nonvanishing third derivative, the derivative of the height at `s₀`
changes with the time at nonzero speed, and this is the only degenerate critical point of `F e`
and the only critical point of `F e` on its level, up to the period. -/
structure IsBirthDeathAt (F : ℝ → Knot3) (e s₀ : ℝ) : Prop where
  /-- The parameter `s₀` is a critical point of the height of `F e`. -/
  crit : deriv ((F e).height 0) s₀ = 0
  /-- The second derivative of the height vanishes there. -/
  flat : iteratedDeriv 2 ((F e).height 0) s₀ = 0
  /-- The third derivative of the height does not vanish there. -/
  cubic : iteratedDeriv 3 ((F e).height 0) s₀ ≠ 0
  /-- The derivative of the height at `s₀` passes through zero at nonzero speed. -/
  speed : deriv (fun u => deriv ((F u).height 0) s₀) e ≠ 0
  /-- There is no other degenerate critical point at the time `e`. -/
  unique : ∀ s : ℝ, deriv ((F e).height 0) s = 0 → iteratedDeriv 2 ((F e).height 0) s = 0 →
    ∃ k : ℤ, s - s₀ = k * (2 * Real.pi)
  /-- There is no other critical point on the level of `s₀` at the time `e`. -/
  level : ∀ s : ℝ, deriv ((F e).height 0) s = 0 → (F e).height 0 s = (F e).height 0 s₀ →
    ∃ k : ℤ, s - s₀ = k * (2 * Real.pi)

/-- The product of the speed `∂_u ∂_s h` and the third derivative `∂_s³ h` of the height at a
birth or death: the pair of critical points exists at the times `u` near `e` with
`(u - e) * birthSign F e s₀ < 0`. -/
def birthSign (F : ℝ → Knot3) (e s₀ : ℝ) : ℝ :=
  deriv (fun u => deriv ((F u).height 0) s₀) e * iteratedDeriv 3 ((F e).height 0) s₀

end Invariance

end Kontsevich

end
