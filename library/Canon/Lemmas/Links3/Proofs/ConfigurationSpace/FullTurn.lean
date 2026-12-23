import Canon.Lemmas.ConfigurationSpace.PureWinding
import Canon.Lemmas.ConfigurationSpace.StandardLoops
import Canon.Published3.ConfigurationSpace.FullTurn

/-!
# Full turns of two neighbouring points

The winding numbers of the pure braids are computed with full turns of two punctures of the unit
disc.  The affine bijection that carries the points `1, …, n` to the punctures carries the official
full twists to them.

## Main results

* `Published3.Links.FullTurn.fullTurn_apply_eq`
-/

open ConfigurationSpace (toPunctures toPunctures_halfTurnPoint)

namespace Published3.Links.FullTurn

/-- **The full turn of two punctures**, in which the point `k` starts at the puncture `π k`, is the
affine image of the official full twist. -/
theorem fullTurn_apply_eq {n : ℕ} (i : Fin (n - 1)) (π : Equiv.Perm (Fin n)) (t : unitInterval)
    (k : Fin n) : (_root_.ConfigurationSpace.fullTurn i π t).1 k =
      toPunctures n ((ConfigurationSpace.fullTurn i t).1 (π k)) := by
  rw [_root_.ConfigurationSpace.fullTurn_apply, ← toPunctures_halfTurnPoint]
  refine congrArg (toPunctures n) ?_
  change _ = Braid.halfTwistPoints i (2 * t) (π k)
  rw [Braid.halfTwistPoints, _root_.ConfigurationSpace.halfTurnPoint, Braid.slot, Braid.slot]
  split_ifs <;> ring

end Published3.Links.FullTurn
