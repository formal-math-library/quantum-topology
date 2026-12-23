/-
Deleting a letter from a word.
-/
import Canon.Lemmas.GroupTheory.ReducedFree.Deletion

/-!
# Deleting a letter from a word

The deletion of a generator of the reduced free group is induced by the deletion of the letter
from the words, and two words have the same deleted class exactly when their coefficients at the
words without repeated letters that avoid the letter agree.

## Main results

* `ReducedFreeGroup.mk_deleteWord`, `ReducedFreeGroup.mk_deleteWord_eq_iff`.
-/

namespace ReducedFreeGroup

open FreeGroup

variable {n : ℕ} (k : Fin (n + 1))

/-- The deletion of the letter `k` from the words. -/
def deleteWord : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin n) :=
  FreeGroup.lift (Fin.insertNth (α := fun _ => FreeGroup (Fin n)) k 1 of)

@[simp]
theorem deleteWord_self : deleteWord k (of k) = 1 := by
  rw [deleteWord, lift_apply_of, Fin.insertNth_apply_same]

@[simp]
theorem deleteWord_succAbove (i : Fin n) : deleteWord k (of (k.succAbove i)) = of i := by
  rw [deleteWord, lift_apply_of, Fin.insertNth_apply_succAbove]

/-- Deleting the letter from a word deletes the generator from its class. -/
theorem mk_deleteWord (w : FreeGroup (Fin (n + 1))) :
    mk _ (deleteWord k w) = delete k (mk _ w) := by
  refine DFunLike.congr_fun (FreeGroup.ext_hom ((mk _).comp (deleteWord k))
    ((delete k).comp (mk _)) fun i => ?_) w
  induction i using Fin.succAboveCases k with
  | x => simp [delete_self]
  | p i => simp [delete_succAbove]

/-- Two words have the same class after deleting the letter exactly when their coefficients at
words without repeated letters that avoid it agree. -/
theorem mk_deleteWord_eq_iff {g h : FreeGroup (Fin (n + 1))} :
    mk _ (deleteWord k g) = mk _ (deleteWord k h) ↔
      ∀ v : List (Fin (n + 1)), v.Nodup → k ∉ v →
        magnusSubwordCoeff v g = magnusSubwordCoeff v h := by
  rw [mk_deleteWord, mk_deleteWord, ← inv_mul_eq_one, ← _root_.map_inv, ← _root_.map_mul,
    ← MonoidHom.mem_ker, ker_delete, inv_mul_mem_reducedNormal_iff]

end ReducedFreeGroup
