import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Abel

/-!
# Sums over the permutations of three letters

* `Gauge.AxelrodSinger.sum_perm_three`: the permutations of three letters.
-/

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- The permutations of three letters. -/
theorem sum_perm_three {R : Type*} [AddCommMonoid R] (f : Equiv.Perm (Fin 3) → R) :
    ∑ σ, f σ = f 1 + f (finRotate 3) + f (finRotate 3 * finRotate 3) + f (Equiv.swap 0 1) +
      f (Equiv.swap 0 2) + f (Equiv.swap 1 2) := by
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, finRotate 3,
    finRotate 3 * finRotate 3, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

end Gauge.AxelrodSinger

end
