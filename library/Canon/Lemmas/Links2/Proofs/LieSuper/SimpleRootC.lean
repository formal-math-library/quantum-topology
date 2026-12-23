/-
The simple roots of type `C` of the proofs and the official ones.
-/
import Canon.Lemmas.LieSuper.Kac.RootsC
import Canon.Published2.ClassicalRoots

/-!
# Simple roots of type `C`

The proofs write the simple roots of type `C` for the first vectors of a sequence. They are the
official simple roots of the frame that these vectors form.

## Main statement

* `Published2.Links.LieSuper.simpleRoot_eq`
-/

namespace Published2.Links.LieSuper

/-- The simple roots of type `C` which the proofs form from the vectors `u 0, …, u n` of a sequence
are the official simple roots of type `C` of the frame of these vectors, for all sequences. -/
theorem simpleRoot_eq {V : Type*} [AddCommGroup V] (n : ℕ) (u : ℕ → V) (i : Fin (n + 1)) :
    LieSuperalgebraB.RootsC.simpleRoot n u i =
      ClassicalRoots.simpleRootC (fun j : Fin (n + 1) => u j) i := by
  rw [LieSuperalgebraB.RootsC.simpleRoot, ClassicalRoots.simpleRootC]
  rcases Nat.lt_or_ge i n with h | h
  · rw [if_pos h, dif_pos (Nat.succ_lt_succ h)]
  · rw [if_neg h.not_gt, dif_neg (Nat.succ_le_succ h).not_gt, two_nsmul,
      Nat.le_antisymm (Nat.lt_succ_iff.1 i.2) h]

end Published2.Links.LieSuper
