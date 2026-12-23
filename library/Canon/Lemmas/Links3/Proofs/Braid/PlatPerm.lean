/-
The permutation of the positions by a braid word, in both descriptions.
-/
import Canon.Lemmas.Braid.PlatOrientation
import Canon.Lemmas.Links3.Proofs.Braid.PosPerm

/-!
# The permutation of a braid word

`Braid.platPerm` permutes all natural numbers, and the official `Braid.BraidGroup.toPerm` the
positions of the strands. On these positions they agree, and the other numbers stay.

## Main results

* `Published3.Links.PlatPerm.platPerm_apply`
* `Published3.Links.PlatPerm.platPerm_apply_of_le`
-/

namespace Published3.Links.PlatPerm

open Braid

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- **The permutation of a braid word** on the positions of the strands is the official one. -/
theorem platPerm_apply (j : Fin n) :
    platPerm (w.map fun x => x.1.val) j =
      BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)) j := by
  induction w with
  | nil => exact congrArg Fin.val (DFunLike.congr_fun (map_one (BraidGroup.toPerm n)) j).symm
  | cons x w ih =>
    rw [PosPerm.toPerm_mk_cons, List.map_cons, platPerm_cons, Equiv.Perm.mul_apply, ih,
      Equiv.Perm.mul_apply, BraidGroup.adjSwap]
    simp only [Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> rfl

/-- The positions without a strand stay. -/
theorem platPerm_apply_of_le {k : ℕ} (hk : n ≤ k) : platPerm (w.map fun x => x.1.val) k = k := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have := x.1.isLt
    rw [List.map_cons, platPerm_cons, Equiv.Perm.mul_apply, ih]
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

end Published3.Links.PlatPerm
