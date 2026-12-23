import Canon.Lemmas.Braid.ShortCircuitClosure.CycleWord
import Canon.Lemmas.Braid.ShortCircuitDiagram
import Canon.Published3.Braid.CycleWord

/-!
# The cycle word and the positions of the strands

Two notions of the proofs on closed braids and short-circuit closures, and the official ones.

## Main results

* `Published3.Links.CycleWord.cycleWord_eq`: the two cycle words are the same word.
* `Published3.Links.CycleWord.natPos_eq`: the position of a strand below a word is given by the
  inverse of the permutation of the braid.
-/

open Braid Braid.BraidGroup

namespace Published3.Links.CycleWord

/-- **The cycle words agree.** -/
theorem cycleWord_eq (b : Bool) (k : ℕ) :
    _root_.Braid.cycleWord b k = Published3.Braid.cycleWord k b := by
  refine List.ext_getElem ((length_cycleWord b k).trans (by simp [Published3.Braid.cycleWord]))
    fun i h₁ h₂ => ?_
  simp [_root_.Braid.cycleWord, Published3.Braid.cycleWord]

/-- **The positions of the strands.** The strand that starts at the point `j` above the word `w`
ends at the point to which the inverse of the permutation of the braid of `w` sends `j`: the
official permutation takes the lower end of a strand to its upper end. -/
theorem natPos_eq {n : ℕ} (w : List (Fin (n - 1) × Bool)) (j : Fin n) :
    Traversal.natPos (Traversal.natWord w) j = (toPerm n (mk n (FreeGroup.mk w)))⁻¹ j := by
  rw [← strandPerm_eq_toPerm_inv, Traversal.strandPerm_val]

end Published3.Links.CycleWord
