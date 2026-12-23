/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Cluster.ThetaBases.Step
import Canon.Lemmas.Cluster.Scattering.PrincipalData

/-!
# The exchange matrix of the initial seed of `A_prin`

The initial seed of `A_prin` has the exchange matrix with the blocks `ε`, `1`, `-1` and `0`.  Its
rows at the exchangeable indices are those of fixed data with principal coefficients.

## Main statements

* `FurtherTheorems.ThetaBases.scaledMatrix_fromBlocks`;
* `FurtherTheorems.ThetaBases.isScaledFullRank_fromBlocks`.
-/

namespace FurtherTheorems.ThetaBases

open Cluster Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {d : ι → ℕ+} {ε : Matrix ι ι ℤ}

/-- In the coordinates of the walls the rows are the matrix of the fixed data with principal
coefficients. -/
theorem scaledMatrix_fromBlocks (ex : Finset ι) (d : ι → ℕ+) (ε : Matrix ι ι ℤ) :
    scaledMatrix (Sum.elim d d) ((fromBlocks ε 1 (-1) 0).transpose.submatrix id Subtype.val :
        Matrix (ι ⊕ ι) (ex.map Function.Embedding.inl : Finset (ι ⊕ ι)) ℤ) =
      principalCoefficientMatrix (Matrix.of fun i (j : ex) => dualBasisPoint d (ε j) i) d := by
  ext i ⟨j, hj⟩
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hj
  rcases i with a | a
  · simp [scaledMatrix, principalCoefficientMatrix, dualBasisPoint, multiplierLcm_sumElim_self]
  · simp [scaledMatrix, principalCoefficientMatrix, dualBasisPoint, multiplierLcm_sumElim_self,
      one_apply, eq_comm]

/-- The rows are those of fixed data of full rank. -/
theorem isScaledFullRank_fromBlocks
    (hd : HasMultipliers (Matrix.of fun i (j : ex) => dualBasisPoint d (ε j) i) d)
    (hskew : ∀ i j : ex, dualBasisPoint d (ε j) i = -dualBasisPoint d (ε i) j) :
    IsScaledFullRank (Sum.elim d d)
      ((fromBlocks ε 1 (-1) 0).transpose.submatrix id Subtype.val :
        Matrix (ι ⊕ ι) (ex.map Function.Embedding.inl : Finset (ι ⊕ ι)) ℤ) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [scaledMatrix_fromBlocks]
  · exact principalCoefficientMatrix_skew hskew
  · exact hasMultipliers_principalCoefficientMatrix hd
  · exact principalCoefficientMatrix_mulVec_injective _ d

end FurtherTheorems.ThetaBases
