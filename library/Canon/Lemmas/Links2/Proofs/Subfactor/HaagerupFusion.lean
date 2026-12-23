import Canon.Lemmas.Subfactor.HaagerupGram
import Canon.Published2.Haagerup.FusionRules
import Mathlib.Data.Fintype.Option

/-!
# Fusion matrices of the Haagerup subfactor

The proof that the Haagerup subfactor has the right principal graphs counts with two matrices of
natural numbers.  They are the official fusion matrices, up to the names of the bimodules.

## Main results

* `Published2.Links.Haagerup.evenMatrix_eq`: the matrix on the `N`-`N`-bimodules.
* `Published2.Links.Haagerup.dualMatrix_eq`: the matrix on the `N`-`M`-bimodules.
-/

namespace Published2.Links.Haagerup

open _root_.Subfactor.HaagerupGram Published2.Haagerup

/-- The official name of an `N`-`N`-bimodule: `S ^ i` is `Sum.inl i` in the proofs and officially
`(i, 0)`, and `S ^ i Y` is `Sum.inr i` in the proofs and officially `(i, 1)`. -/
noncomputable def evenLabel : ZMod 3 ⊕ ZMod 3 ≃ ZMod 3 × ZMod 2 :=
  .ofBijective (Sum.elim (·, 0) (·, 1)) (by decide)

/-- The official name of an `N`-`M`-bimodule, which has a number in the proofs: the first three are
`X`, `S X` and `S² X`, and the last is the fourth bimodule. -/
noncomputable def oddLabel : Fin 4 ≃ Option (ZMod 3) :=
  .ofBijective ![some 0, some 1, some 2, none] (by decide)

/-- The matrix of the proofs on the `N`-`N`-bimodules of the Haagerup subfactor is the official
fusion matrix. -/
theorem evenMatrix_eq : evenMatrix (ZMod 3) = fusionMatrix.submatrix evenLabel evenLabel := by
  decide

/-- The matrix of the proofs on the `N`-`M`-bimodules of the Haagerup subfactor is the official
fusion matrix. -/
theorem dualMatrix_eq : dualMatrix = fusionMatrixOdd.submatrix oddLabel oddLabel := by
  decide

end Published2.Links.Haagerup
