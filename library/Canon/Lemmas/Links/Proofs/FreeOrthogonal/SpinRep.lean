import Canon.Lemmas.Links.Proofs.QuantumGroup.IrreducibleSubspace
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.SpinCorep
import Canon.Published.FreeOrthogonal.IrreducibleCorep

/-!
# The irreducible corepresentations of a free orthogonal quantum group

The `k`-th irreducible corepresentation of `O⁺(F)` is the restriction of the `k`-th tensor power of
the fundamental one to the irreducible subspace. `Published.FreeOrthogonal.irreducibleCorep F k` and
`FreeOrth.spinRep D w k` write it as a matrix, each in an orthonormal basis of its own. Here `D` is
a cup datum whose matrix is a multiple of the transpose of `F`, and `w` is any matrix over any
algebra, such as the fundamental matrix or its image under a homomorphism.

## Main results

* `Published.Links.SpinRep.exists_spinRep_eq`: the two matrices agree up to a unitary change of the
  basis, which is the same for all matrices `w`.
* `Published.Links.SpinRep.exists_spinRep_ofAdmissible_eq`: the same for every invertible matrix `F`
  with `F F̄ ∈ ℝ 1`.
-/

namespace Published.Links.SpinRep

open FreeOrth Published.FreeOrthogonal Matrix CompactMatrixQuantumGroup

universe u

variable {n : ℕ} {F : GL (Fin n) ℂ} {D : CupData n} {z : ℂ}

/-- The projection onto the range of an isometry fixes every matrix with columns in the range. -/
theorem mul_conjTranspose_mul_eq {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι]
    [DecidableEq μ] {E : Matrix κ ι ℂ} {S : Matrix κ μ ℂ} (hE : Eᴴ * E = 1)
    (h : ∀ p, ∃ x, S *ᵥ Pi.single p 1 = E *ᵥ x) : E * (Eᴴ * S) = S := by
  refine Matrix.ext_of_mulVec_single fun p => ?_
  obtain ⟨x, hx⟩ := h p
  rw [← mulVec_mulVec, ← mulVec_mulVec, hx, mulVec_mulVec x Eᴴ, hE, one_mulVec]

/-- The two isometries onto the irreducible subspace agree up to a unitary matrix. -/
theorem exists_spinIso_eq_mul {F : Matrix (Fin n) (Fin n) ℂ} (hz : z ≠ 0) (hD : D.mat = z • Fᵀ)
    (k : ℕ) : ∃ V : Matrix (Fin (irreducibleDim F k)) (Fin (spinDim D k)) ℂ,
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ spinIso D k = irreducibleFrame F k * V := by
  obtain ⟨V, hV⟩ := IrreducibleSubspace.exists_spinIso_eq_of_subspace_eq D (k := k) (F := F) (by
    rw [hD, transpose_smul, transpose_transpose, IrreducibleSubspace.irreducibleSubspace_smul F hz])
  have h (x : Fin (spinDim D k) → ℂ) :
      spinIso D k *ᵥ x = irreducibleFrame F k *ᵥ (V (WithLp.toLp 2 x)).ofLp :=
    (congrArg WithLp.ofLp (hV (WithLp.toLp 2 x))).trans (irreducibleFrame_mulVec F k _).symm
  have hE := conjTranspose_mul_irreducibleFrame F k
  have hS := spinIso_isometry D k
  have h1 := mul_conjTranspose_mul_eq hE fun p => ⟨_, h (Pi.single p 1)⟩
  have h2 := mul_conjTranspose_mul_eq hS (S := irreducibleFrame F k) fun p =>
    ⟨(V.symm (WithLp.toLp 2 (Pi.single p 1))).ofLp, by rw [h]; simp⟩
  refine ⟨(irreducibleFrame F k)ᴴ * spinIso D k, ?_, ?_, h1.symm⟩
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, h1, hS]
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, h2, hE]

/-- The tensor powers of the image of a matrix under a homomorphism. -/
theorem wordPow_map {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B)
    (w : Matrix (Fin n) (Fin n) A) (k : ℕ) : wordPow (w.map φ) k = (wordPow w k).map φ := by
  ext I J
  rw [map_apply, wordPow_apply, wordPow_apply, map_list_prod, List.map_ofFn]
  rfl

/-- To compress by two isometries, one after the other, is to compress by their composite. -/
theorem compress_mul {A : Type*} [Ring A] [Algebra ℂ A] {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    [Fintype μ] (E : Matrix κ ι ℂ) (V : Matrix ι μ ℂ) (w : Matrix κ κ A) :
    compress (E * V) w = compress V (compress E w) := by
  simp only [compress, conjTranspose_mul, scalarMat_mul, Matrix.mul_assoc]

/-- To compress the image of a matrix under a homomorphism is to take the image of the
compression. -/
theorem compress_map {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (E : Matrix κ ι ℂ) (w : Matrix κ κ A) :
    compress E (w.map φ) = (compress E w).map φ := by
  simp only [compress, Matrix.map_mul, map_scalarMat]

/-- **The irreducible corepresentations.** Let the matrix of the cup datum `D` be a multiple of the
transpose of `F`. There is a unitary `V`, the change between two orthonormal bases of the
irreducible subspace, such that `FreeOrth.spinRep D w k` is `V* M V` for every matrix `w` over any
algebra, where `M` is the restriction of the `k`-th tensor power of `w` to the irreducible subspace
in the basis of `Published.FreeOrthogonal.irreducibleEmbedding F k`. If `w` is the image of the
fundamental matrix of `O⁺(F)` under a homomorphism `φ` of algebras, then `M` is the image of the
matrix of `Published.FreeOrthogonal.irreducibleCorep F k`. -/
theorem exists_spinRep_eq (hz : z ≠ 0) (hD : D.mat = z • F.valᵀ) (k : ℕ) :
    ∃ V : Matrix (Fin (irreducibleCorep F k).dim) (Fin (spinDim D k)) ℂ,
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      (∀ {A : Type u} [Ring A] [Algebra ℂ A] (w : Matrix (Fin n) (Fin n) A),
        spinRep D w k = scalarMat A Vᴴ * (Matrix.of fun (p q : Fin (irreducibleCorep F k).dim) =>
          ∑ a, ∑ b, (star (irreducibleEmbedding F.val k (EuclideanSpace.single p 1) a) *
            irreducibleEmbedding F.val k (EuclideanSpace.single q 1) b) •
              (List.ofFn fun l => w (a l) (b l)).prod) * scalarMat A V) ∧
      ∀ {A : Type u} [Ring A] [Algebra ℂ A] (φ : (freeOrthogonal F).carrier →ₐ[ℂ] A),
        spinRep D ((freeOrthogonal F).fund.map φ) k =
          scalarMat A Vᴴ * (irreducibleCorep F k).mat.map φ * scalarMat A V := by
  obtain ⟨V, h1, h2, h3⟩ := exists_spinIso_eq_mul hz hD k
  have key {A : Type u} [Ring A] [Algebra ℂ A] (w : Matrix (Fin n) (Fin n) A) :
      spinRep D w k = compress V (compress (irreducibleFrame F.val k) (wordPow w k)) := by
    rw [spinRep, h3, compress_mul]
  refine ⟨V, h1, h2, fun w => ?_, fun φ => ?_⟩
  · rw [key, compress_wordPow]
    rfl
  · rw [key, wordPow_map, compress_map, compress_wordPow]
    rfl

variable [NeZero n] {c : ℝ} (hc : c ≠ 0)
  (hF : F.val * F.val.map (starRingEnd ℂ) = (c : ℂ) • 1)

/-- The matrix `FreeOrth.spinRep` for the cup datum of an admissible matrix `F` is the matrix of
`Published.FreeOrthogonal.irreducibleCorep F k`, up to a unitary `V`. -/
theorem exists_spinRep_ofAdmissible_eq (k : ℕ) :
    ∃ V : Matrix (Fin (irreducibleCorep F k).dim)
        (Fin (spinDim (CupData.ofAdmissible F.val c hc hF) k)) ℂ,
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      spinRep (CupData.ofAdmissible F.val c hc hF) (freeOrthogonal F).fund k =
        scalarMat _ Vᴴ * (irreducibleCorep F k).mat * scalarMat _ V := by
  obtain ⟨z, hz, hD⟩ := CupData.exists_ofAdmissible_mat F.val c hc hF
  obtain ⟨V, h1, h2, -, h⟩ := exists_spinRep_eq hz hD k
  exact ⟨V, h1, h2, h (AlgHom.id ℂ _)⟩

end Published.Links.SpinRep
