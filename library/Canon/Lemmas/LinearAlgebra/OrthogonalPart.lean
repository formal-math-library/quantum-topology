/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SymmetryType.OrthogonalGroup
import Mathlib.Analysis.Matrix.Order

/-!
# The orthogonal part of an invertible matrix

An invertible real matrix is the product of an orthogonal matrix and a positive semidefinite one.
The orthogonal matrix is unique and depends continuously on the given one.

## Main definition

* `Matrix.GeneralLinearGroup.orthogonalPart A`: the orthogonal matrix.

## Main results

* `Matrix.GeneralLinearGroup.orthogonalPart_eq`: uniqueness.
* `Matrix.GeneralLinearGroup.continuous_orthogonalPart`
-/

noncomputable section

open Filter
open scoped MatrixOrder Topology

namespace Matrix.GeneralLinearGroup

variable {n : ℕ} {A : GL (Fin n) ℝ} {R S : orthogonalGroup (Fin n) ℝ}

private theorem transpose_mul_self (R : orthogonalGroup (Fin n) ℝ) :
    (R : Matrix (Fin n) (Fin n) ℝ)ᵀ * R = 1 :=
  (mem_orthogonalGroup_iff' _ _).1 R.2

private theorem self_mul_transpose (R : orthogonalGroup (Fin n) ℝ) :
    (R : Matrix (Fin n) (Fin n) ℝ) * (R : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
  (mem_orthogonalGroup_iff _ _).1 R.2

/-- **Polar decomposition.** -/
private theorem exists_posSemidef (A : GL (Fin n) ℝ) :
    ∃ R : orthogonalGroup (Fin n) ℝ,
      ((R : Matrix (Fin n) (Fin n) ℝ)ᵀ * (A : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  set B := (A : Matrix (Fin n) (Fin n) ℝ)
  have hS : (Bᵀ * B).PosSemidef := posSemidef_conjTranspose_mul_self B
  set P := CFC.sqrt (Bᵀ * B)
  have hP : P * P = Bᵀ * B := CFC.sqrt_mul_sqrt_self _ hS.nonneg
  have hP' : P.PosSemidef := nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (Bᵀ * B))
  have hB : IsUnit B.det := (isUnit_iff_isUnit_det _).1 A.isUnit
  have hu : IsUnit P.det := by
    refine isUnit_of_mul_isUnit_left (y := P.det) ?_
    rw [← det_mul, hP, det_mul, det_transpose]
    exact hB.mul hB
  have h1 : (B * P⁻¹)ᵀ * B = P := by
    rw [transpose_mul, transpose_nonsing_inv, show Pᵀ = P from hP'.1, mul_assoc, ← hP,
      nonsing_inv_mul_cancel_left _ _ hu]
  refine ⟨⟨B * P⁻¹, (mem_orthogonalGroup_iff' _ _).2 ?_⟩, h1.symm ▸ hP'⟩
  show (B * P⁻¹)ᵀ * (B * P⁻¹) = 1
  rw [← mul_assoc, h1, mul_nonsing_inv _ hu]

private theorem eq_of_posSemidef
    (h : ((R : Matrix (Fin n) (Fin n) ℝ)ᵀ * (A : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (h' : ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ * (A : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :
    R = S := by
  have key (T : orthogonalGroup (Fin n) ℝ)
      (hT : ((T : Matrix (Fin n) (Fin n) ℝ)ᵀ * (A : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :
      CFC.sqrt ((A : Matrix (Fin n) (Fin n) ℝ)ᵀ * (A : Matrix (Fin n) (Fin n) ℝ)) =
        (T : Matrix (Fin n) (Fin n) ℝ)ᵀ * (A : Matrix (Fin n) (Fin n) ℝ) := by
    refine CFC.sqrt_unique ?_ hT.nonneg
    have h1 : ((T : Matrix (Fin n) (Fin n) ℝ)ᵀ * (A : Matrix (Fin n) (Fin n) ℝ))ᵀ =
        (T : Matrix (Fin n) (Fin n) ℝ)ᵀ * (A : Matrix (Fin n) (Fin n) ℝ) := hT.1
    nth_rw 1 [← h1]
    rw [transpose_mul, transpose_transpose, mul_assoc, ← mul_assoc (T : Matrix (Fin n) (Fin n) ℝ),
      self_mul_transpose, one_mul]
  have h1 := (key R h).symm.trans (key S h')
  exact Subtype.ext (transpose_injective (A.isUnit.mul_right_cancel h1))

/-- **The orthogonal part** of an invertible real matrix in its polar decomposition. -/
def orthogonalPart (A : GL (Fin n) ℝ) : orthogonalGroup (Fin n) ℝ :=
  (exists_posSemidef A).choose

/-- The other factor is positive semidefinite. -/
theorem posSemidef_transpose_orthogonalPart_mul (A : GL (Fin n) ℝ) :
    ((orthogonalPart A : Matrix (Fin n) (Fin n) ℝ)ᵀ *
      (A : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
  (exists_posSemidef A).choose_spec

/-- **The orthogonal part is unique.** -/
theorem orthogonalPart_eq
    (h : ((R : Matrix (Fin n) (Fin n) ℝ)ᵀ * (A : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :
    orthogonalPart A = R :=
  eq_of_posSemidef (posSemidef_transpose_orthogonalPart_mul A) h

/-- The orthogonal part in other orthonormal bases. -/
theorem orthogonalPart_mul_mul (R S : orthogonalGroup (Fin n) ℝ) (A : GL (Fin n) ℝ) :
    orthogonalPart (Unitary.toUnits R * A * Unitary.toUnits S) = R * orthogonalPart A * S := by
  refine orthogonalPart_eq ?_
  convert (posSemidef_transpose_orthogonalPart_mul A).conjTranspose_mul_mul_same
    (S : Matrix (Fin n) (Fin n) ℝ) using 1
  show ((R : Matrix (Fin n) (Fin n) ℝ) * (orthogonalPart A : Matrix (Fin n) (Fin n) ℝ) *
    (S : Matrix (Fin n) (Fin n) ℝ))ᵀ * ((R : Matrix (Fin n) (Fin n) ℝ) *
      (A : Matrix (Fin n) (Fin n) ℝ) * (S : Matrix (Fin n) (Fin n) ℝ)) =
    (S : Matrix (Fin n) (Fin n) ℝ)ᵀ * _ * _
  simp only [transpose_mul, mul_assoc]
  rw [← mul_assoc (R : Matrix (Fin n) (Fin n) ℝ)ᵀ, transpose_mul_self, one_mul]

private theorem isClosed_posSemidef :
    IsClosed {P : Matrix (Fin n) (Fin n) ℝ | P.PosSemidef} := by
  have h1 : {P : Matrix (Fin n) (Fin n) ℝ | P.PosSemidef} =
      {P | Pᵀ = P} ∩ ⋂ v : Fin n → ℝ, {P | 0 ≤ v ⬝ᵥ P *ᵥ v} := by
    ext P
    simp [posSemidef_iff_dotProduct_mulVec, IsHermitian]
  rw [h1]
  exact (isClosed_eq continuous_id.matrix_transpose continuous_id).inter
    (isClosed_iInter fun v => isClosed_le continuous_const
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)))

/-- **The orthogonal part depends continuously on the matrix.** -/
theorem continuous_orthogonalPart :
    Continuous (orthogonalPart : GL (Fin n) ℝ → orthogonalGroup (Fin n) ℝ) := by
  have := compactSpace_orthogonalGroup n
  refine continuous_iff_continuousAt.2 fun A =>
    isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (.of_forall fun _ => trivial)
      fun R _ h => (orthogonalPart_eq ?_).symm
  obtain ⟨U, hU, h1⟩ := mapClusterPt_iff_ultrafilter.1 h
  have h2 : Tendsto (fun B : GL (Fin n) ℝ => (orthogonalPart B : Matrix (Fin n) (Fin n) ℝ)ᵀ *
      (B : Matrix (Fin n) (Fin n) ℝ)) U (𝓝 ((R : Matrix (Fin n) (Fin n) ℝ)ᵀ * A)) :=
    (((continuous_id.matrix_transpose.comp continuous_subtype_val).tendsto R).comp h1).mul
      ((Units.continuous_val.tendsto A).comp hU)
  exact isClosed_posSemidef.mem_of_tendsto h2
    (.of_forall posSemidef_transpose_orthogonalPart_mul)

end Matrix.GeneralLinearGroup
