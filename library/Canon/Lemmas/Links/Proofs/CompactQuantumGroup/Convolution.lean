import Canon.Lemmas.QuantumGroup.Haar.Convolution
import Canon.Published.CompactQuantumGroup.Convolution
import Canon.Published.CompactQuantumGroup.CorepMatrix

/-!
# Convolution on a compact quantum group, defined twice

For a comultiplication `Δ : A → A ⊗ A` of a unital C*-algebra, `QuantumHaar` and
`Published.CompactQuantumGroup` both define the matrices over `A` on which `Δ` is the product of
matrices, the convolution of two bounded functionals, and the two convolution operators of a bounded
functional.  The slice maps that enter the convolutions are chosen in `QuantumHaar` among the
bounded maps with the values `φ a • b`, and are the continuous extension of `a ⊗ b ↦ φ a • b` in
`Published.CompactQuantumGroup`.  They are equal, and so are all the notions built on them.

## Main results

* `Published.Links.CompactQuantumGroup.isComulMat_iff`: the matrices are the same.
* `Published.Links.CompactQuantumGroup.leftSlice_eq`, `rightSlice_eq`, `prodState_eq`: the slice
  maps and the product functionals are equal.
* `Published.Links.CompactQuantumGroup.conv_eq`, `leftConv_eq`, `rightConv_eq`: the convolution and
  the two convolution operators are equal.
-/

open CStarMinTensor

universe u

namespace Published.Links.CompactQuantumGroup

open Published.CompactQuantumGroup

variable {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]

/-- The slice map `φ ⊗ id` of a bounded functional is the same map in `CStarMinTensor.leftSlice` and
in `Published.CompactQuantumGroup.sliceLeft`. -/
theorem leftSlice_eq (φ : StrongDual ℂ A) :
    (leftSlice φ : CStarMinTensor A B →L[ℂ] B) = sliceLeft φ := by
  have h : ∃ S : CStarMinTensor A B →L[ℂ] B, ∀ a b, S (tmul a b) = φ a • b :=
    ⟨sliceLeft φ, sliceLeft_tmul φ⟩
  refine clm_ext fun a b => ?_
  rw [leftSlice, dif_pos h, h.choose_spec, sliceLeft_tmul]

/-- The slice map `id ⊗ φ` of a bounded functional is the same map in `CStarMinTensor.rightSlice`
and in `Published.CompactQuantumGroup.sliceRight`. -/
theorem rightSlice_eq (φ : StrongDual ℂ B) :
    (rightSlice φ : CStarMinTensor A B →L[ℂ] A) = sliceRight φ := by
  rw [rightSlice, leftSlice_eq, sliceRight]

/-- The functional `φ ⊗ ψ` is the same in `CStarMinTensor.prodState` and in
`Published.CompactQuantumGroup.prodDual`. -/
theorem prodState_eq (φ : StrongDual ℂ A) (ψ : StrongDual ℂ B) : prodState φ ψ = prodDual φ ψ := by
  rw [prodState, leftSlice_eq, prodDual]

variable (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A)

/-- **Corepresentation matrices.** A square matrix over `A` satisfies `QuantumHaar.IsComulMat`
exactly when it satisfies `Published.CompactQuantumGroup.IsCorepMatrix`. -/
theorem isComulMat_iff {ι : Type*} [Fintype ι] (v : Matrix ι ι A) :
    QuantumHaar.IsComulMat Δ v ↔ IsCorepMatrix Δ v :=
  Iff.rfl

/-- **The convolution of two bounded functionals** is the same functional in `QuantumHaar.conv` and
in `Published.CompactQuantumGroup.conv`. -/
theorem conv_eq (φ ψ : StrongDual ℂ A) : QuantumHaar.conv Δ φ ψ = conv Δ φ ψ := by
  rw [QuantumHaar.conv, prodState_eq, conv]
  rfl

/-- **The left convolution operator** `(φ ⊗ id) Δ` of a bounded functional is the same map in
`QuantumHaar.leftConv` and in `Published.CompactQuantumGroup.leftConv`. -/
theorem leftConv_eq (φ : StrongDual ℂ A) : QuantumHaar.leftConv Δ φ = leftConv Δ φ := by
  rw [QuantumHaar.leftConv, leftSlice_eq, leftConv]
  rfl

/-- **The right convolution operator** `(id ⊗ φ) Δ` of a bounded functional is the same map in
`QuantumHaar.rightConv` and in `Published.CompactQuantumGroup.rightConv`. -/
theorem rightConv_eq (φ : StrongDual ℂ A) : QuantumHaar.rightConv Δ φ = rightConv Δ φ := by
  rw [QuantumHaar.rightConv, rightSlice_eq, rightConv]
  rfl

end Published.Links.CompactQuantumGroup
