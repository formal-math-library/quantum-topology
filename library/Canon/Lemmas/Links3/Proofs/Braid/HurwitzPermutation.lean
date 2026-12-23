import Canon.Lemmas.Braid.HurwitzPair
import Canon.Lemmas.Links3.Proofs.Braid.PosPerm

/-!
# The permutation of a word of Hurwitz moves

`Braid.hurwitzPerm` permutes all natural numbers, and the official `Braid.BraidGroup.toPerm` the
positions of the strands.  On these positions they agree, and the other numbers stay.

## Main results

* `Published3.Links.HurwitzPermutation.hurwitzPerm_apply`
* `Published3.Links.HurwitzPermutation.hurwitzPerm_apply_of_le`
-/

namespace Published3.Links.HurwitzPermutation

open Braid PosPerm

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- **The permutation of a word of moves** on the positions of the strands is the official one. -/
theorem hurwitzPerm_apply (j : Fin n) :
    hurwitzPerm (letters w) j = BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)) j := by
  induction w with
  | nil => exact congrArg Fin.val (DFunLike.congr_fun (map_one (BraidGroup.toPerm n)) j).symm
  | cons x w ih =>
    refine (congrArg (Equiv.swap (x.1 : ℕ) (x.1 + 1)) ih).trans ?_
    rw [toPerm_mk_cons, Equiv.Perm.mul_apply, BraidGroup.adjSwap]
    simp only [Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> rfl

/-- The positions without a strand stay. -/
theorem hurwitzPerm_apply_of_le {k : ℕ} (hk : n ≤ k) : hurwitzPerm (letters w) k = k :=
  Braid.hurwitzPerm_apply_of_le (fun a ha => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    have := x.1.isLt
    dsimp only
    omega) hk

end Published3.Links.HurwitzPermutation
