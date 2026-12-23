/-
The finitary permutations of the natural numbers, in the proofs and in the library.
-/
import Canon.Published2.FinitarySymmetricGroup
import Canon.VonNeumann.Witnesses.FinitaryPermutations

/-!
# The finitary permutations of the natural numbers

The proofs about factors use the group of the permutations of `ℕ` that fix every number from some
point on. It is the finitary symmetric group of `ℕ`.

## Main statement

* `Published2.Links.VonNeumann.finitaryPerm_eq`.
-/

namespace Published2.Links.VonNeumann

/-- The group of finitary permutations of the proofs is the official finitary symmetric group
of `ℕ`. -/
theorem finitaryPerm_eq : GroupVonNeumann.finitaryPerm = finitarySymmetricGroup ℕ :=
  SetLike.ext fun _ => GroupVonNeumann.mem_finitaryPerm_iff_finite

end Published2.Links.VonNeumann
