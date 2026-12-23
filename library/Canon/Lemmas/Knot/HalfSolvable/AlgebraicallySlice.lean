/-
Half-solvable knots are algebraically slice.
-/
import Canon.Lemmas.MixedLemmas.HalfSolvable.AlgebraicallySlice
import Canon.Lemmas.MixedLemmas.HalfSolvable.SurfaceSolution

/-!
# Half-solvable knots are algebraically slice

A knot that is solvable at a half-integral level is half-solvable in the sense of the classes of the
infinite cyclic covering, so its Seifert forms vanish on a direct summand of half the rank.

## Main results

* `Knot.IsSolvable.isAlgebraicallySlice`.
-/

open scoped Manifold

namespace Knot

/-- **Half-solvable knots are algebraically slice**: so are the knots solvable at any half-integral
level, as their solutions are solutions of level one half. -/
theorem IsSolvable.isAlgebraicallySlice {n : ℕ}
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSolvable (2 * n + 1) K) : IsAlgebraicallySlice K :=
  MixedLemmas.HalfSolvable.isAlgebraicallySlice
    (MixedLemmas.HalfSolvable.isHalfSolvable_of_isSolvable (2 * n).succ_pos h)

end Knot
