import Canon.Lemmas.Lie.FixedPointFreePair.Cycle
import Canon.Published.KacMoody.AffineCartanA

/-!
# The Cartan matrix of a cycle

`LieAlgebra.FixedPointFreePair.cycleMatrix` and `Published.KacMoody.affineCartanA` are both the
Cartan matrix of the cycle whose vertices are the residues modulo `n`.

## Main result

* `Published.Links.CycleMatrix.cycleMatrix_eq_affineCartanA`: the two matrices are equal.
-/

namespace Published.Links.CycleMatrix

open LieAlgebra.FixedPointFreePair KacMoody

/-- The Cartan matrix of a cycle, `LieAlgebra.FixedPointFreePair.cycleMatrix`, is the affine Cartan
matrix of type `A`, `Published.KacMoody.affineCartanA`, for every number `n` of vertices. -/
theorem cycleMatrix_eq_affineCartanA (n : ℕ) : Matrix.of cycleMatrix = affineCartanA n := by
  ext i k
  have h : i = k - 1 ↔ k = i + 1 := eq_sub_iff_add_eq.trans eq_comm
  simp only [Matrix.of_apply, cycleMatrix, affineCartanA, h, mul_ite, mul_one, mul_zero]
  ring

end Published.Links.CycleMatrix
