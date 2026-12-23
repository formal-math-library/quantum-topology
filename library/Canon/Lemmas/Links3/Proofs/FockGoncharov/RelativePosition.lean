import Canon.FockGoncharov.HigherTeichmuller.FlagDuality
import Canon.Lemmas.FockGoncharov.Atlas.SmallStrata

/-!
# The relative position of two flags: two versions that agree

Proofs in the library read the relative position of two flags off two frames of them, by double
cosets of the upper triangular matrices (`FockGoncharov.IsInPosition`).  For invertible matrices
this is the official relative position of the flags spanned by their columns
(`FockGoncharov.HasRelativePosition`), with the same permutation.
-/

open Matrix
open scoped MatrixGroups

namespace Published3.Links.RelativePosition

variable {m : ℕ}

/-- Multiplication by a permutation matrix on the right permutes the columns. -/
theorem mul_posMatrix (s : Equiv.Perm (Fin m)) (A : Matrix (Fin m) (Fin m) ℂ) :
    A * FockGoncharov.posMatrix s = A.submatrix id s :=
  PEquiv.mul_toMatrix_toPEquiv _ _

/-- An element of the upper triangular subgroup is an invertible upper triangular matrix. -/
theorem isBorelMatrix_of_mem {U : GL (Fin m) ℂ} (hU : U ∈ HigherTeichmuller.borelUpper m ℂ) :
    FockGoncharov.IsBorelMatrix (U : Matrix (Fin m) (Fin m) ℂ) :=
  ⟨hU, U.isUnit.map detMonoidHom |>.ne_zero⟩

/-- Two frames are in the position of `s` in the sense of the proof if and only if the flags spanned
by their columns are in relative position `s` in the official sense. -/
theorem isInPosition_iff_hasRelativePosition (s : Equiv.Perm (Fin m)) (X Y : GL (Fin m) ℂ) :
    FockGoncharov.IsInPosition s (X : Matrix (Fin m) (Fin m) ℂ) Y ↔
      FockGoncharov.HasRelativePosition (QuotientGroup.mk X : FockGoncharov.Flag ℂ m)
        (QuotientGroup.mk Y) s := by
  constructor
  · rintro ⟨M, U, hM, hU, h⟩
    let M' := GeneralLinearGroup.mkOfDetNeZero M hM.2
    let U' := GeneralLinearGroup.mkOfDetNeZero U hU.2
    refine ⟨X * M', Y * U'⁻¹, ?_, ?_, ?_⟩
    · rw [QuotientGroup.eq, _root_.mul_inv_rev, inv_mul_cancel_right]
      exact (HigherTeichmuller.borelUpper m ℂ).inv_mem hM.1
    · rw [QuotientGroup.eq, _root_.mul_inv_rev, inv_mul_cancel_right, inv_inv]
      exact hU.1
    · rw [← mul_posMatrix, Units.val_mul, Units.val_mul, h, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.mul_assoc, show U * (U'⁻¹ : GL (Fin m) ℂ) = 1 from U'.mul_inv, Matrix.mul_one,
        Matrix.mul_assoc]
      rfl
  · rintro ⟨g, g', hg, hg', h⟩
    refine ⟨_, _, isBorelMatrix_of_mem (QuotientGroup.eq.1 hg.symm),
      isBorelMatrix_of_mem (QuotientGroup.eq.1 hg'), ?_⟩
    rw [← mul_posMatrix] at h
    rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc _ _ (FockGoncharov.posMatrix s), ← h,
      ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
    group

end Published3.Links.RelativePosition
