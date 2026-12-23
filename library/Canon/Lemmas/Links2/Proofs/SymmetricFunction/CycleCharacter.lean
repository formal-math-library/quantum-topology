import Canon.Lemmas.LMOV.Congruence.Characteristic

/-!
# Characters of symmetric groups at a cycle

`LMOV.Congruence.cycleCharacter n A` is the value of the official character
`SymmetricFunction.symmetricCharacter A` at the cycle type with the one part `n`, for every positive
`n` and every Young diagram `A`.  For `n = 0`, where there is no cycle, it is `0`.

## Main results

* `Published2.Links.SymmetricFunction.cycleCharacter_succ`: the agreement.
* `Published2.Links.SymmetricFunction.cycleCharacter_zero`: the excluded value.
-/

open SymmetricFunction LMOV.Congruence

namespace Published2.Links.SymmetricFunction

/-- **The character at a cycle is the official character at the cycle type of this cycle.**  The
cycle type of a cycle of length `n + 1` has one part, and in the official convention the index `n`
stands for the parts of length `n + 1`. -/
theorem cycleCharacter_succ (n : ℕ) (A : YoungDiagram) :
    cycleCharacter (n + 1) A = symmetricCharacter A (Finsupp.single n 1) :=
  cycleCharacter_eq_symmetricCharacter n.succ_pos A

/-- For the length `0` the character at a cycle is `0`. -/
theorem cycleCharacter_zero (A : YoungDiagram) : cycleCharacter 0 A = 0 := by
  rw [cycleCharacter, Nat.cast_zero, zero_mul]

end Published2.Links.SymmetricFunction
