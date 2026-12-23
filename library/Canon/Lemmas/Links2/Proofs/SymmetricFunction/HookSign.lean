/-
The sign of a hook and the official characters of the symmetric groups.
-/
import Canon.Lemmas.LMOV.Congruence.CycleCharacter
import Canon.Lemmas.Links2.Proofs.SymmetricFunction.CycleCharacter
import Canon.Lemmas.SymmetricFunction.SmallDiagrams

/-!
# The sign of a hook

`LMOV.Congruence.hookSign ν` is `(-1) ^ leg` for a hook `ν` and `0` for the other Young diagrams.
For a diagram with `n > 0` cells it is the value of the official character
`SymmetricFunction.symmetricCharacter ν` at the cycles of length `n`, and for the empty diagram it
is the only value of the trivial character of the trivial group.

## Main results

* `Published2.Links.SymmetricFunction.hookSign_eq_symmetricCharacter`
* `Published2.Links.SymmetricFunction.hookSign_bot`
-/

open SymmetricFunction LMOV.Congruence

namespace Published2.Links.SymmetricFunction

/-- For a Young diagram with `n + 1` cells the sign of the hook is the value of its official
character at the cycles of length `n + 1`. -/
theorem hookSign_eq_symmetricCharacter {n : ℕ} {ν : YoungDiagram} (hν : ν.card = n + 1) :
    (hookSign ν : ℚ) = symmetricCharacter ν (Finsupp.single n 1) := by
  rw [← cycleCharacter_succ, cycleCharacter_eq n.succ_pos hν]

/-- For the empty Young diagram the sign of the hook is the value of the official character at the
partition without parts. -/
theorem hookSign_bot : (hookSign ⊥ : ℚ) = symmetricCharacter ⊥ 0 := by
  have h : powerSumExpansion ⊥ = 1 := by
    rw [powerSumExpansion, SmallDiagrams.schur_bot, map_one]
  have h0 : (⊥ : YoungDiagram).rowLen 1 = 0 := by simp [YoungDiagram.rowLen]
  have h1 : (⊥ : YoungDiagram).colLen 0 = 0 := by simp [YoungDiagram.colLen]
  simp [symmetricCharacter, h, cycleTypeCentralizer, hookSign, h0, h1]

end Published2.Links.SymmetricFunction
