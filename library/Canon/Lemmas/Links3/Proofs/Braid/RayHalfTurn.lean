import Canon.Braid.Homological.HalfTwist
import Canon.Lemmas.Braid.Homological.Ray.Sector

/-!
# The half turn in the coordinate of two neighbouring punctures

The official half twist `Braid.halfTwist n i` of the unit disc exchanges the standard punctures
`p_i` and `p_{i+1}`, which lie at distance `1 / (n + 1)` from their midpoint `m`.  In the coordinate
`(n + 1) (z - m)` these punctures are `-1` and `1`, and the half twist is the half turn
`Braid.Ray.halfTurn` of the plane, for all `n` and `i`.

## Main result

* `Published3.Links.coe_halfTwist_eq_halfTurn`: the half twist is the half turn.
-/

namespace Published3.Links

open Braid

/-- **The half twist is the half turn** in the coordinate in which the two punctures that it
exchanges are `-1` and `1`. -/
theorem coe_halfTwist_eq_halfTurn (n : ℕ) (i : Fin (n - 1)) (z : Metric.closedBall (0 : ℂ) 1) :
    (((halfTwist n i).1 z : Metric.closedBall (0 : ℂ) 1) : ℂ) =
      standardMid n i + Ray.halfTurn ((n + 1) * (z - standardMid n i)) / (n + 1) := by
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have key := Ray.rotate_eq_add_mul_halfTurn (standardMid n i) hn z
  rw [mul_one_div] at key
  refine key.trans ?_
  push_cast
  rw [one_div, div_inv_eq_mul, mul_comm _ ((n : ℂ) + 1), mul_comm _ (Ray.halfTurn _),
    div_eq_mul_inv]

end Published3.Links
