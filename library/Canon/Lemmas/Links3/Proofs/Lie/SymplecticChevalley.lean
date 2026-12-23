import Canon.Lemmas.LieAlgebra.Classification.ClassicalC
import Canon.Published3.Lie.SymplecticChevalley

/-!
# The Chevalley generators of the symplectic Lie algebra, twice

The proofs about the classification of Lie algebras have the Chevalley generators of the symplectic
Lie algebra as matrices.  They are the matrices of the official generators.

## Main results

* `Published3.Links.SymplecticChevalley.coe_chevalleyE`, `coe_chevalleyF` and `coe_chevalleyH`.
-/

open LieAlgebra.Symplectic Matrix

namespace Published3.Links.SymplecticChevalley

variable (K : Type*) [Field K] {k : ℕ} (i : Fin (k + 1))

/-- **The official generator `e_i` has the matrix of the other one.** -/
theorem coe_chevalleyE :
    (Symplectic.chevalleyE K i).1 = LieAlgebra.Symplectic.chevalleyE K k i := by
  induction i using Fin.lastCases with
  | last => simp [Symplectic.chevalleyE, LieAlgebra.Symplectic.chevalleyE, Symplectic.ofBlocks,
      upper_apply]
  | cast i => simp [Symplectic.chevalleyE, LieAlgebra.Symplectic.chevalleyE, Symplectic.ofBlocks,
      levi_apply]

/-- The official generator `f_i` has the matrix of the other one. -/
theorem coe_chevalleyF :
    (Symplectic.chevalleyF K i).1 = LieAlgebra.Symplectic.chevalleyF K k i := by
  induction i using Fin.lastCases with
  | last => simp [Symplectic.chevalleyF, LieAlgebra.Symplectic.chevalleyF, Symplectic.ofBlocks,
      lower_apply]
  | cast i => simp [Symplectic.chevalleyF, LieAlgebra.Symplectic.chevalleyF, Symplectic.ofBlocks,
      levi_apply]

/-- **The official generator `h_i` has the matrix of the other one.** -/
theorem coe_chevalleyH :
    (Symplectic.chevalleyH K i).1 = LieAlgebra.Symplectic.chevalleyH K k i := by
  induction i using Fin.lastCases with
  | last => simp [Symplectic.chevalleyH, LieAlgebra.Symplectic.chevalleyH, Symplectic.ofBlocks,
      levi_apply]
  | cast i => simp [Symplectic.chevalleyH, LieAlgebra.Symplectic.chevalleyH, Symplectic.ofBlocks,
      levi_apply]

end Published3.Links.SymplecticChevalley
