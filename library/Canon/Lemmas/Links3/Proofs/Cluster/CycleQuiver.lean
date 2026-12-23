/-
The exchange matrix of an oriented cycle.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.CycleRun
import Canon.Published3.Cluster.CycleQuiver

/-!
# The oriented cycle

The signed number of arrows between two vertices of the oriented `N`-cycle, for vertices given as
natural numbers less than `N`, is the entry of the official exchange matrix.

## Main results

* `Published3.Links.CycleQuiver.cycleArrows_eq`: the numbers of arrows agree.
-/

namespace Published3.Links.CycleQuiver

open GarsideBaxter.DonaldsonThomas

/-- The next vertex on the cycle. -/
private theorem cycleNext_eq {N : ℕ} (i : Fin N) : cycleNext N i = finRotate N i := by
  obtain _ | n := N
  · exact i.elim0
  · simp [cycleNext, Fin.val_add_one, Fin.ext_iff]

/-- **The numbers of arrows agree.** -/
theorem cycleArrows_eq {N : ℕ} (i j : Fin N) : cycleArrows N i j = cycleQuiver N i j := by
  simp only [cycleArrows, cycleQuiver, cycleNext_eq, Fin.val_inj, Matrix.of_apply]

end Published3.Links.CycleQuiver
