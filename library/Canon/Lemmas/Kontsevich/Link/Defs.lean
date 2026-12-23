/-
Families of links in the proof that the Kontsevich integral is invariant: the vocabulary.
-/
import Canon.Lemmas.Kontsevich.Link.Picture
import Canon.Lemmas.Kontsevich.Invariance.Defs

/-!
# Families of links for the invariance of the Kontsevich integral

The proof that the final Kontsevich integral is an isotopy invariant of links follows a link
along a generic isotopy, as for knots (`Canon.Lemmas.Kontsevich.Invariance.Defs`): the integral
is constant while the link stays a Morse link, and it is multiplied by a fixed series, on the
circle of the component concerned, when a pair of critical points of the height is born on a
component.  This file fixes the vocabulary of that proof for links with `k` components.

## Main definitions

* `Kontsevich.LinkInvariance.IsSmoothFamily`: a family of links that is jointly smooth.
* `Kontsevich.LinkInvariance.HasDistinctCriticalValues`: the critical points of the height, on
  all components, lie on pairwise different levels.
* `Kontsevich.LinkInvariance.IsBirthDeathAt`: a simple birth or death of a pair of critical
  points on one component.
* `Kontsevich.LinkInvariance.birthSign`: the sign that tells on which side of the time of a
  birth the pair of critical points exists.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Kontsevich

namespace LinkInvariance

variable {k : ℕ}

/-- A family `F u` of links in `ℝ³` each of whose components is smooth in the time `u` and the
parameter of the circle jointly. -/
def IsSmoothFamily (F : ℝ → Link3 k) : Prop :=
  ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2

/-- The critical points of the height on the link `L` lie on pairwise different levels: two
critical parameters, on any components, with the same height lie on the same component and are
the same point of its circle. -/
def HasDistinctCriticalValues (L : Link3 k) : Prop :=
  ∀ (i j : Fin k) (s s' : ℝ), deriv (L.height i) s = 0 → deriv (L.height j) s' = 0 →
    L.height i s = L.height j s' → i = j ∧ ∃ n : ℤ, s - s' = n * (2 * Real.pi)

/-- The family `F` of links has a simple birth or death of a pair of critical points of the
height at the time `e`, on the component `i` and at the parameter `s₀`: at `s₀` the height of
the component `i` of `F e` has a critical point with vanishing second and nonvanishing third
derivative, the derivative of the height at `s₀` changes with the time at nonzero speed, and
this is the only degenerate critical point of `F e` and the only critical point of `F e` on its
level, on all components and up to the period. -/
structure IsBirthDeathAt (F : ℝ → Link3 k) (e : ℝ) (i : Fin k) (s₀ : ℝ) : Prop where
  /-- The parameter `s₀` is a critical point of the height of the component `i` of `F e`. -/
  crit : deriv ((F e).height i) s₀ = 0
  /-- The second derivative of the height vanishes there. -/
  flat : iteratedDeriv 2 ((F e).height i) s₀ = 0
  /-- The third derivative of the height does not vanish there. -/
  cubic : iteratedDeriv 3 ((F e).height i) s₀ ≠ 0
  /-- The derivative of the height at `s₀` passes through zero at nonzero speed. -/
  speed : deriv (fun u => deriv ((F u).height i) s₀) e ≠ 0
  /-- There is no other degenerate critical point at the time `e`, on any component. -/
  unique : ∀ (j : Fin k) (s : ℝ), deriv ((F e).height j) s = 0 →
    iteratedDeriv 2 ((F e).height j) s = 0 → j = i ∧ ∃ n : ℤ, s - s₀ = n * (2 * Real.pi)
  /-- There is no other critical point on the level of `s₀` at the time `e`, on any
  component. -/
  level : ∀ (j : Fin k) (s : ℝ), deriv ((F e).height j) s = 0 →
    (F e).height j s = (F e).height i s₀ → j = i ∧ ∃ n : ℤ, s - s₀ = n * (2 * Real.pi)

/-- The product of the speed `∂_u ∂_s h` and the third derivative `∂_s³ h` of the height of the
component `i` at a birth or death: the pair of critical points exists at the times `u` near `e`
with `(u - e) * birthSign F e i s₀ < 0`. -/
def birthSign (F : ℝ → Link3 k) (e : ℝ) (i : Fin k) (s₀ : ℝ) : ℝ :=
  deriv (fun u => deriv ((F u).height i) s₀) e * iteratedDeriv 3 ((F e).height i) s₀

end LinkInvariance

end Kontsevich

end
