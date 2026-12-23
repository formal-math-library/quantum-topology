/-
The hyperbolic cosine of the distance of the upper half-space.
-/
import Canon.Hyperbolic.Basic
import Canon.Lemmas.Hyperbolic.HalfSpaceAux

/-!
# The distance of the upper half-space by its hyperbolic cosine

## Main results

* `Hyperbolic.UpperHalfSpace.eq_hyperbolicDist_iff`: the distance of two points is the only
  non-negative number with the hyperbolic cosine of the other usual formula.
-/

namespace Hyperbolic.UpperHalfSpace

/-- The distance `Hyperbolic.UpperHalfSpace.hyperbolicDist` of two points of the upper half-space
is the number `d ≥ 0` with `cosh d = 1 + (|p.z - q.z|² + (p.t - q.t)²) / (2 p.t q.t)`. -/
theorem eq_hyperbolicDist_iff (p q : UpperHalfSpace) (d : ℝ) :
    d = hyperbolicDist p q ↔ 0 ≤ d ∧
      Real.cosh d = 1 + (Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) / (2 * p.t * q.t) := by
  have h : Real.cosh (hyperbolicDist p q) = _ := HalfSpaceAux.cosh_rawDist p.z q.z p.2 q.2
  have h0 : 0 ≤ hyperbolicDist p q := HalfSpaceAux.rawDist_nonneg p.z p.t q.z q.t
  refine ⟨fun e => e ▸ ⟨h0, h⟩, fun e => ?_⟩
  rw [← abs_of_nonneg e.1, ← abs_of_nonneg h0]
  exact le_antisymm (Real.cosh_le_cosh.1 (e.2.trans h.symm).le)
    (Real.cosh_le_cosh.1 (h.trans e.2.symm).le)

end Hyperbolic.UpperHalfSpace
