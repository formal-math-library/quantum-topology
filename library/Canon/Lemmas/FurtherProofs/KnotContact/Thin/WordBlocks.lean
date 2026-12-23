/-
Braid words in the middle of many blocks.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Passage
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Units
import Mathlib.Data.List.ReduceOption

/-!
# Words in blocks

A braid word is put into consecutive blocks, with empty ones before and after it.

## Main definitions

* `KnotContact.Thin.Blocks.ofWord k M w`: the word `w` among `M` blocks, from the block `k` on.
* `KnotContact.Thin.unknotWord n`: a word on `n` strands that closes up to an unknot.
-/

noncomputable section

namespace KnotContact.Thin

open Braid NgDGA

variable {n : ℕ}

namespace Blocks

/-- The letters of a word in consecutive blocks, after `k` empty blocks, among `M` blocks. -/
def ofWord (k M : ℕ) (w : List (Fin (n - 1) × Bool)) : Blocks n :=
  List.replicate k none ++ (w.map some ++ List.replicate (M - k - w.length) none)

variable {k M : ℕ} {w : List (Fin (n - 1) × Bool)}

theorem length_ofWord (h : k + w.length ≤ M) : (ofWord k M w).length = M := by
  simp only [ofWord, List.length_append, List.length_replicate, List.length_map]
  omega

theorem reduceOption_ofWord : (ofWord k M w).reduceOption = w := by
  simp only [ofWord, List.reduceOption_append, List.reduceOption_replicate_none, List.nil_append,
    List.append_nil]
  simp [List.reduceOption]

/-- The blocks before and after the word are empty. -/
theorem getD_ofWord {j : ℕ} (hj : j < k ∨ k + w.length ≤ j) :
    (ofWord k M w).getD j none = none := by
  rw [ofWord]
  rcases hj with hj | hj
  · rw [List.getD_append _ _ _ _ (by simpa using hj), List.getD_replicate _ hj]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_append_right _ _ _ _ (by simp; omega)]
    simp

theorem slot_ofWord (h : k + w.length ≤ M) : (ofWord k M w).slot M = strandPerm w := by
  rw [slot, List.take_of_length_le (length_ofWord h).le, reduceOption_ofWord]

/-- The twist is that of the letters, the first one on the right. -/
theorem twist_ofWord (τ : ℕ → Fin (n - 1) × Bool → Twist ℤ (Fin n)) (q : ℕ) :
    (ofWord k M w).twist τ q = (w.mapIdx fun i g => blockTwist τ q (i + k) g).reverse.prod := by
  have h (a : ℕ) (f : ℕ → Option (Fin (n - 1) × Bool) → Twist ℤ (Fin n)) (hf : ∀ j, f j none = 1) :
      ((List.replicate a none).mapIdx f).reverse.prod = 1 := by
    induction a generalizing f with
    | zero => simp
    | succ a ih =>
      rw [List.replicate_succ, List.mapIdx_cons, List.reverse_cons, List.prod_append,
        ih _ fun j => hf (j + 1), hf]
      simp
  rw [twist, ofWord, List.mapIdx_append, List.mapIdx_append]
  simp only [List.reverse_append, List.prod_append]
  rw [h _ _ fun _ => rfl, h _ _ fun _ => rfl, one_mul, mul_one, List.length_replicate]
  congr 2
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

end Blocks

/-- The word with each generator once, in order: its closure is an unknot. -/
def unknotWord (n : ℕ) : List (Fin (n - 1) × Bool) :=
  List.ofFn fun k => (k, true)

@[simp]
theorem length_unknotWord (n : ℕ) : (unknotWord n).length = n - 1 := by
  simp [unknotWord]

/-- The closure of the word is a knot. -/
theorem sameCycle_unknotWord (n : ℕ) (i j : Fin n) :
    (strandPerm (unknotWord n)).SameCycle i j := by
  have h : ∀ w : List (Fin (n - 1) × Bool),
      strandPerm w = (w.map fun g => strandSwap g.1).reverse.prod := fun w => by
    induction w with
    | nil => rfl
    | cons g w ih =>
      rw [strandPerm_cons, ih, List.map_cons, List.reverse_cons, List.prod_append,
        List.prod_singleton]
      rfl
  have := sameCycle_prod_strandSwap i j
  rwa [h, unknotWord, List.map_ofFn]

end KnotContact.Thin
