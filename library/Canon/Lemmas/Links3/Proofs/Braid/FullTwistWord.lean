import Canon.Lemmas.JonesDichotomy.FullTwist
import Canon.Published3.Braid.FullTwistWord
import Canon.Published3.Braid.ShiftWord

/-!
# The word of the full twist

The proofs build the word in which one strand runs once around the strands before it from the inside,
by recursion. It is the official Jucys–Murphy word. The full twist of the first `m` of `n` strands,
written as a product of Jucys–Murphy words, is the official word of the full twist of `m` strands,
read on `n` strands.

## Main results

* `Published3.Links.FullTwistWord.jmWord_eq`: the Jucys–Murphy words agree.
* `Published3.Links.FullTwistWord.fullTwistWord_eq`: the words of the full twist agree.
-/

namespace Published3.Links.FullTwistWord

open JonesRep.Generic (jmWord)

variable {m n : ℕ}

/-- The Jucys–Murphy word as a word with positive letters. -/
theorem jmWord_eq_positiveBraidWord (k : ℕ) (hk : k < n) :
    jmWord n k hk = positiveBraidWord
      ((List.ofFn fun i : Fin k => (⟨i, by omega⟩ : Fin (n - 1))).reverse ++
        List.ofFn fun i : Fin k => (⟨i, by omega⟩ : Fin (n - 1))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [jmWord, ih (by omega), List.ofFn_succ', List.concat_eq_append, List.reverse_append]
    simp [positiveBraidWord]

/-- **Jucys–Murphy words agree**: the word of the strand `k` is the official one. -/
theorem jmWord_eq (k : Fin n) : jmWord n k k.isLt = jucysMurphyWord k :=
  jmWord_eq_positiveBraidWord k k.isLt

/-- The word of the strand `k` among `n` strands is the official one of the strand `k` among `m`
strands, read on `n` strands. -/
theorem jmWord_eq_shiftWord (hm : m ≤ n) (k : Fin m) :
    jmWord n k (k.isLt.trans_le hm) = shiftWord 0 (by omega) (jucysMurphyWord k) := by
  rw [jmWord_eq_positiveBraidWord]
  simp [shiftWord, jucysMurphyWord, positiveBraidWord, List.map_ofFn, Function.comp_def]

/-- **Words of the full twist agree**: the full twist of the first `m` of `n` strands is the
official word of the full twist of `m` strands, read on `n` strands. -/
theorem fullTwistWord_eq (hm : m ≤ n) :
    JonesRep.Generic.fullTwistWord n m hm = shiftWord 0 (by omega) (fullTwistWord m) := by
  have h : JonesRep.Generic.fullTwistWord n m hm =
      (List.finRange m).flatMap fun k : Fin m => jmWord n k (k.isLt.trans_le hm) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [JonesRep.Generic.fullTwistWord, ih, List.finRange_succ_last]
      simp [List.flatMap_map]
  rw [h, shiftWord, fullTwistWord, List.map_flatMap]
  exact congrArg (List.flatMap · _) (funext fun k => jmWord_eq_shiftWord hm k)

end Published3.Links.FullTwistWord
