import Canon.Lemmas.Quantum.NLTS.LocalCode.Expansion
import Canon.Published.QuantumTanner.ProductExpansion
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Product expansion of a pair of check matrices

Product expansion is a property of two linear codes, `Published.QuantumTanner.IsProductExpanding`.
For codes of one length it is also stated in terms of their check matrices, as
`Quantum.NLTS.IsProductExpanding`. Every linear code has a check matrix.

## Main results

* `Published.Links.CheckMatrixExpansion.uncurry_mem_sup_iff`: the arrays that `H ⊗ G` annihilates
  are the sums of an array with columns in `ker H` and an array with rows in `ker G`.
* `Published.Links.CheckMatrixExpansion.isProductExpanding_iff`: the two properties agree.
* `Published.Links.CheckMatrixExpansion.exists_ker_mulVecLin_eq`: every code has a check matrix.
-/

open LinearMap Matrix Published.QuantumTanner
open Function (curry uncurry)

namespace Published.Links.CheckMatrixExpansion

variable {F ι ρ ρ' : Type*} [Field F] [Fintype ι] {H : Matrix ρ ι F} {G : Matrix ρ' ι F}

/-- The columns of an array are in the code with the check matrix `H` if and only if `H` annihilates
the array. -/
theorem uncurry_mem_columnCode_iff {X : Matrix ι ι F} :
    uncurry X ∈ columnCode (ker H.mulVecLin) ι ↔ H * X = 0 := by
  refine (Submodule.mem_iInf _).trans ?_
  simp only [Submodule.mem_comap, mem_ker, mulVecLin_apply, funext_iff, ← Matrix.ext_iff]
  exact forall_comm

/-- The rows of an array are in the code with the check matrix `G` if and only if the transpose of
`G` annihilates the array from the right. -/
theorem uncurry_mem_rowCode_iff {X : Matrix ι ι F} :
    uncurry X ∈ rowCode ι (ker G.mulVecLin) ↔ X * Gᵀ = 0 := by
  refine (Submodule.mem_iInf _).trans (Iff.trans ?_ funext_iff.symm)
  refine forall_congr' fun i => ?_
  rw [mul_apply_eq_vecMul, vecMul_transpose]
  rfl

/-- An array is the sum of an array with columns in the code with the check matrix `H` and an array
with rows in the code with the check matrix `G` if and only if `H ⊗ G` annihilates it. -/
theorem uncurry_mem_sup_iff {X : Matrix ι ι F} :
    uncurry X ∈ columnCode (ker H.mulVecLin) ι ⊔ rowCode ι (ker G.mulVecLin) ↔
      H * X * Gᵀ = 0 := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨c, hc, r, hr, hX⟩ := Submodule.mem_sup.1 h
    obtain rfl : Matrix.of (curry c) + Matrix.of (curry r) = X := congrArg curry hX
    rw [Matrix.mul_add, uncurry_mem_columnCode_iff.1 hc, zero_add, Matrix.mul_assoc,
      uncurry_mem_rowCode_iff.1 hr, Matrix.mul_zero]
  · obtain ⟨C, hC⟩ := (ker H.mulVecLin).exists_isCompl
    set P := toMatrix' ((ker H.mulVecLin).projection C hC)
    have hP (v) : P *ᵥ v = (ker H.mulVecLin).projection C hC v := toMatrix'_mulVec _ _
    have h₁ : H * P = 0 := mulVec_injective <| funext fun v => by
      rw [← mulVec_mulVec, hP, zero_mulVec]
      exact Submodule.projection_apply_mem hC v
    have h₂ : P * (X * Gᵀ) = X * Gᵀ := by
      rw [Matrix.mul_assoc] at h
      ext i j
      exact congrFun ((hP _).trans (Submodule.projection_apply_of_mem_left hC
        (x := (X * Gᵀ).col j) (funext fun i => congrFun (congrFun h i) j))) i
    refine Submodule.mem_sup.2 ⟨uncurry (P * X), uncurry_mem_columnCode_iff.2 ?_,
      uncurry (X - P * X), uncurry_mem_rowCode_iff.2 ?_, ?_⟩
    · rw [← Matrix.mul_assoc, h₁, Matrix.zero_mul]
    · rw [Matrix.sub_mul, Matrix.mul_assoc, h₂, sub_self]
    · exact congrArg uncurry (add_sub_cancel (P * X) X)

/-- The number of places where a word does not vanish is its Hamming weight. -/
theorem ncard_eq_hammingNorm {α β : Type*} [Fintype α] [DecidableEq β] [Zero β] (x : α → β) :
    {i | x i ≠ 0}.ncard = hammingNorm x := by
  rw [hammingNorm, ← Set.ncard_coe_finset]
  simp

/-- **Product expansion of check matrices.** The matrices `H` and `G` are product-expanding in the
sense of `Quantum.NLTS.IsProductExpanding` if and only if the codes with these check matrices are
product-expanding in the sense of `Published.QuantumTanner.IsProductExpanding`, with the same
constant. -/
theorem isProductExpanding_iff [DecidableEq F] (κ : ℝ) :
    Quantum.NLTS.IsProductExpanding κ H G ↔
      IsProductExpanding (ker H.mulVecLin) (ker G.mulVecLin) κ := by
  have hx (X : Matrix ι ι F) : {s : ι × ι | X s.1 s.2 ≠ 0}.ncard = hammingNorm (uncurry X) :=
    ncard_eq_hammingNorm (uncurry X)
  have hc (X : Matrix ι ι F) : {j | ∃ i, X i j ≠ 0}.ncard = hammingNorm fun j i => X i j := by
    simp only [← ncard_eq_hammingNorm, Function.ne_iff, Pi.zero_apply]
  have hr (X : Matrix ι ι F) : {i | ∃ j, X i j ≠ 0}.ncard = hammingNorm fun i j => X i j := by
    simp only [← ncard_eq_hammingNorm, Function.ne_iff, Pi.zero_apply]
  simp only [Quantum.NLTS.IsProductExpanding, IsProductExpanding, hx, hc, hr, Nat.cast_add, mul_add,
    mul_assoc]
  refine ⟨fun h x hx => ?_, fun h X hX => ?_⟩
  · obtain ⟨X, Y, he, hX, hY, hle⟩ := h (Matrix.of (curry x)) (uncurry_mem_sup_iff.1 hx)
    exact ⟨uncurry X, uncurry_mem_columnCode_iff.2 hX, uncurry Y, uncurry_mem_rowCode_iff.2 hY,
      congrArg uncurry he.symm, hle⟩
  · obtain ⟨c, hc, r, hr, he, hle⟩ := h _ (uncurry_mem_sup_iff.2 hX)
    exact ⟨Matrix.of (curry c), Matrix.of (curry r), congrArg curry he.symm,
      uncurry_mem_columnCode_iff.1 hc, uncurry_mem_rowCode_iff.1 hr, hle⟩

/-- Every linear code has a check matrix. -/
theorem exists_ker_mulVecLin_eq (P : Submodule F (ι → F)) :
    ∃ H : Matrix ι ι F, ker H.mulVecLin = P := by
  classical
  obtain ⟨C, hC⟩ := P.exists_isCompl
  refine ⟨toMatrix' (C.projection P hC.symm), ?_⟩
  rw [← toLin'_apply', toLin'_toMatrix', Submodule.ker_projection]

end Published.Links.CheckMatrixExpansion
