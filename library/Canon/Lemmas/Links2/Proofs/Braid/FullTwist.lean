/-
The full twist of two strands: the word of the proofs and the official generator of the pure braid
group.
-/
import Canon.Bridge.Proofs.Braid.Group
import Canon.Lemmas.Braid.Pure
import Canon.Other.Proofs.Lemmas.FiniteType.ClaspLinking

/-!
# The full twist of two strands

`Canon.BraidWord.PureLoop.clasp` is a braid word on two strands with two equal letters.  The braid
it spells is the official generator `Braid.PureBraidGroup.A 0 1` of the pure braid group on two
strands.

## Main result

* `Published2.Links.Braid.ofWord_clasp`: the two agree.
-/

namespace Published2.Links.Braid

/-- **The full twists of two strands agree.**  The braid of the word
`Canon.BraidWord.PureLoop.clasp` is the braid `Braid.PureBraidGroup.A 0 1`, in which the two strands
make one full twist around each other. -/
theorem ofWord_clasp : Canon.BraidGroup.ofWord Canon.BraidWord.PureLoop.clasp =
    Bridge.Braid.groupEquiv 2 (_root_.Braid.PureBraidGroup.A 0 1) := by
  rw [_root_.Braid.PureBraidGroup.A_of_lt (by decide), map_mul, map_mul, map_inv, map_pow,
    Bridge.Braid.groupEquiv_σ]
  simp [Canon.BraidWord.PureLoop.clasp, Canon.BraidGroup.ofWord, pow_two]

end Published2.Links.Braid
