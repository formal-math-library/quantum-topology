/-
Unitary corepresentations with an invertible conjugate, and fundamental matrices.
-/
import Canon.Lemmas.Links.CompactQuantumGroup.FundamentalMatrix
import Canon.Lemmas.Links.Proofs.CompactQuantumGroup.Convolution
import Canon.Lemmas.QuantumGroup.Haar.Unitary

/-!
# Unitary corepresentations with an invertible conjugate

The proofs on the Haar state use `QuantumHaar.IsGood Δ v`: the matrix `v` is a unitary
corepresentation, and its conjugate is invertible. These are the fundamental matrices of compact
matrix quantum groups inside the C*-algebra, by Woronowicz's conditions. The only difference is the
zero algebra: all matrices over it satisfy the conditions, but it contains no quantum group.

## Main results

* `Published.Links.FundamentalMatrix.isGood_iff`: the comparison, for all C*-algebras and all index
  types.
-/

open Published.CompactQuantumGroup

universe u

namespace Published.Links.FundamentalMatrix

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {ι : Type*} [Fintype ι]
  [DecidableEq ι] {v : Matrix ι ι A} {n : ℕ}

/-- The condition of the proofs stays true when the rows and columns are renamed. -/
theorem isGood_submatrix {κ : Type*} [Fintype κ] [DecidableEq κ] (h : QuantumHaar.IsGood Δ v)
    (f : κ ≃ ι) : QuantumHaar.IsGood Δ (v.submatrix f f) := by
  refine ⟨fun i j => (h.comul _ _).trans (f.sum_comp fun k => CStarMinTensor.tmul (v (f i) k)
    (v k (f j))).symm, Unitary.mem_iff.2 ⟨?_, ?_⟩,
      h.isUnit_map_star.map (Matrix.reindexAlgEquiv ℂ A f.symm)⟩
  · exact (Matrix.submatrix_mul_equiv (star v) v f f f).trans
      ((congrArg (Matrix.submatrix · f f) (Unitary.mem_iff.1 h.mem_unitary).1).trans
        (Matrix.submatrix_one_equiv f))
  · exact (Matrix.submatrix_mul_equiv v (star v) f f f).trans
      ((congrArg (Matrix.submatrix · f f) (Unitary.mem_iff.1 h.mem_unitary).2).trans
        (Matrix.submatrix_one_equiv f))

/-- The condition of the proofs does not depend on the names of the rows and columns. -/
theorem isGood_submatrix_iff (e : Fin n ≃ ι) :
    QuantumHaar.IsGood Δ (v.submatrix e e) ↔ QuantumHaar.IsGood Δ v := by
  refine ⟨fun h => ?_, fun h => isGood_submatrix h e⟩
  have := isGood_submatrix h e.symm
  rwa [Matrix.submatrix_submatrix, e.self_comp_symm, Matrix.submatrix_id_id] at this

/-- **The conditions agree.** A square matrix over `A`, with its rows and columns numbered in any
way, satisfies `QuantumHaar.IsGood` exactly when it is the fundamental matrix of a compact matrix
quantum group in `A` or the algebra `A` is zero. -/
theorem isGood_iff (e : Fin n ≃ ι) :
    QuantumHaar.IsGood Δ v ↔ Subsingleton A ∨ IsFundamentalMatrix Δ (v.submatrix e e) := by
  rw [← isGood_submatrix_iff e]
  have hstar (w : Matrix (Fin n) (Fin n) A) : IsUnit (w.map star) ↔ IsUnit w.transpose := by
    rw [← isUnit_star (a := w.transpose)]
    exact Iff.of_eq (congrArg IsUnit (Matrix.ext fun i j => rfl))
  rcases subsingleton_or_nontrivial A with hA | hA
  · have : Subsingleton (CStarMinTensor A A) := subsingleton_of_zero_eq_one
      ((map_zero Δ).symm.trans ((congrArg Δ (Subsingleton.elim 0 1)).trans (map_one Δ)))
    exact iff_of_true ⟨fun i j => Subsingleton.elim _ _, Unitary.mem_iff.2
      ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, isUnit_of_subsingleton _⟩ (Or.inl hA)
  · rw [isFundamentalMatrix_iff, or_iff_right (not_subsingleton A)]
    exact ⟨fun h => ⟨h.mem_unitary, (CompactQuantumGroup.isComulMat_iff Δ _).1 h.comul,
        (hstar _).1 h.isUnit_map_star⟩,
      fun h => ⟨(CompactQuantumGroup.isComulMat_iff Δ _).2 h.2.1, h.1, (hstar _).2 h.2.2⟩⟩

end Published.Links.FundamentalMatrix
