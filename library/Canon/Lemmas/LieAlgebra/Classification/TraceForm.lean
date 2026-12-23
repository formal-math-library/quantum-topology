import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.InvariantForm

/-!
# The trace form of a Lie algebra of matrices

For a Lie subalgebra `S` of the matrices of size `n` the form `(X, Y) ↦ tr (X * Y)` is an
invariant symmetric bilinear form on `S`. It is non-degenerate on the Lie algebra of the matrices
that are skew-adjoint for an invertible symmetric or antisymmetric matrix `J`, when `2` is
invertible: this covers the orthogonal and the symplectic Lie algebras, in all the forms in which
Mathlib has them. It is also non-degenerate on the special linear Lie algebra when the size of
the matrices is invertible. With a basis in the sense of `LieAlgebra.Basis` such a form makes the
Lie algebra semisimple.

## Main definitions

* `LieSubalgebra.matrixTraceForm`: the form `(X, Y) ↦ tr (X * Y)`.

## Main results

* `LieSubalgebra.matrixTraceForm_lieInvariant`: the trace form is invariant.
* `LieSubalgebra.matrixTraceForm_nondegenerate_skewAdjoint`: it is non-degenerate on the
  skew-adjoint matrices of an invertible symmetric or antisymmetric matrix.
* `LieSubalgebra.matrixTraceForm_nondegenerate_so`, `…_so'`, `…_sp`, `…_typeD`, `…_typeB`:
  the orthogonal and symplectic Lie algebras.
* `LieSubalgebra.matrixTraceForm_nondegenerate_sl`: the special linear Lie algebra.
-/

open Matrix

namespace LieSubalgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace form `(X, Y) ↦ tr (X * Y)` of a Lie algebra of matrices. -/
def matrixTraceForm (S : LieSubalgebra R (Matrix n n R)) : LinearMap.BilinForm R S :=
  LinearMap.mk₂ R (fun X Y => Matrix.trace ((X : Matrix n n R) * (Y : Matrix n n R)))
    (fun X X' Y => by simp [add_mul]) (fun c X Y => by simp)
    (fun X Y Y' => by simp [mul_add]) (fun c X Y => by simp)

/-- The value of the trace form of a Lie algebra of matrices at `X` and `Y` is the trace of the
product `X * Y`. -/
@[simp]
theorem matrixTraceForm_apply (S : LieSubalgebra R (Matrix n n R)) (X Y : S) :
    S.matrixTraceForm X Y = Matrix.trace ((X : Matrix n n R) * (Y : Matrix n n R)) :=
  rfl

/-- The trace form is symmetric. -/
theorem matrixTraceForm_isSymm (S : LieSubalgebra R (Matrix n n R)) :
    S.matrixTraceForm.IsSymm :=
  ⟨fun X Y => by simp [Matrix.trace_mul_comm (X : Matrix n n R)]⟩

/-- The trace form is invariant: `tr ([X, Y] * Z) = -tr (Y * [X, Z])`. -/
theorem matrixTraceForm_lieInvariant (S : LieSubalgebra R (Matrix n n R)) :
    S.matrixTraceForm.lieInvariant S := by
  intro X Y Z
  have h := Matrix.trace_mul_cycle (X : Matrix n n R) (Y : Matrix n n R) (Z : Matrix n n R)
  simp only [matrixTraceForm_apply, LieSubalgebra.coe_bracket, Ring.lie_def, sub_mul, mul_sub,
    trace_sub, neg_sub]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact sub_left_inj.mpr (h.trans (Matrix.trace_mul_cycle _ _ _))

/-- A matrix whose products with all matrices have trace zero is zero. -/
theorem _root_.Matrix.eq_zero_of_forall_trace_mul_eq_zero {X : Matrix n n R}
    (h : ∀ Z : Matrix n n R, Matrix.trace (X * Z) = 0) : X = 0 := by
  ext i j
  simpa [Matrix.trace_mul_single] using h (Matrix.single j i 1)

/-- For an invertible symmetric or antisymmetric matrix `J`, with inverse `Ji`, the matrix
`Z - Ji * Zᵀ * J` is skew-adjoint for `J`, for every matrix `Z`. -/
theorem sub_mul_transpose_mul_mem_skewAdjoint {J Ji : Matrix n n R} (hJi : J * Ji = 1)
    (hJt : Jᵀ = J ∨ Jᵀ = -J) (Z : Matrix n n R) :
    Z - Ji * Zᵀ * J ∈ skewAdjointMatricesLieSubalgebra J := by
  have hJi' : Ji * J = 1 := mul_eq_one_comm.mp hJi
  have h1 : Jiᵀ * Jᵀ = 1 := by rw [← Matrix.transpose_mul, hJi, Matrix.transpose_one]
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (Z - Ji * Zᵀ * J)ᵀ * J = J * -(Z - Ji * Zᵀ * J)
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_sub, ← Matrix.mul_assoc J, ← Matrix.mul_assoc J, hJi,
    Matrix.one_mul]
  rcases hJt with h | h
  · rw [h] at h1 ⊢
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
    abel
  · rw [h] at h1 ⊢
    rw [Matrix.mul_neg, neg_eq_iff_eq_neg] at h1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h1]
    simp

/-- The trace form is non-degenerate on the Lie algebra of the matrices that are skew-adjoint
for an invertible symmetric or antisymmetric matrix `J`, if `2` is invertible. -/
theorem matrixTraceForm_nondegenerate_skewAdjoint (J : Matrix n n R) (hJ : IsUnit J)
    (hJt : Jᵀ = J ∨ Jᵀ = -J) (h2 : IsUnit (2 : R)) :
    (skewAdjointMatricesLieSubalgebra J).matrixTraceForm.Nondegenerate := by
  have hrefl : LinearMap.IsRefl (skewAdjointMatricesLieSubalgebra J).matrixTraceForm :=
    (matrixTraceForm_isSymm _).isRefl
  refine hrefl.nondegenerate_iff_separatingLeft.mpr fun X hX => ?_
  obtain ⟨Ji, hJi, hJi'⟩ := isUnit_iff_exists.mp hJ
  have h1 : Jiᵀ * Jᵀ = 1 := by rw [← Matrix.transpose_mul, hJi, Matrix.transpose_one]
  have hXs : (X : Matrix n n R)ᵀ * J = J * -(X : Matrix n n R) :=
    (mem_skewAdjointMatricesSubmodule _ _).mp X.2
  -- the transpose anti-involution sends `X` to `-X`
  have hX' : Jiᵀ * (X : Matrix n n R)ᵀ * Jᵀ = -(X : Matrix n n R) := by
    rcases hJt with h | h
    · rw [h] at h1 ⊢
      rw [Matrix.mul_assoc, hXs, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    · rw [h] at h1 ⊢
      rw [Matrix.mul_neg, neg_eq_iff_eq_neg] at h1
      rw [Matrix.mul_neg, Matrix.mul_assoc, hXs, ← Matrix.mul_assoc, h1]
      simp
  refine Subtype.ext (Matrix.eq_zero_of_forall_trace_mul_eq_zero fun Z => ?_)
  have hZ := hX ⟨_, sub_mul_transpose_mul_mem_skewAdjoint hJi hJt Z⟩
  have h3 : Matrix.trace ((X : Matrix n n R) * (Ji * Zᵀ * J)) =
      -Matrix.trace ((X : Matrix n n R) * Z) := by
    calc Matrix.trace ((X : Matrix n n R) * (Ji * Zᵀ * J))
        = Matrix.trace ((J * (X : Matrix n n R) * Ji * Zᵀ)ᵀ) := by
          rw [Matrix.trace_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = Matrix.trace (Z * (Jiᵀ * (X : Matrix n n R)ᵀ * Jᵀ)) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = -Matrix.trace ((X : Matrix n n R) * Z) := by
          rw [hX', Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm]
  rw [matrixTraceForm_apply, Matrix.mul_sub, Matrix.trace_sub, h3, sub_neg_eq_add, ← two_mul]
    at hZ
  exact (h2.mul_right_eq_zero).mp hZ

/-! ### The orthogonal and symplectic Lie algebras -/

section Classical

open LieAlgebra

variable (n R) (l p q : Type*) [Fintype l] [DecidableEq l] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]

/-- The trace form of the Lie algebra `so n R` of skew-symmetric matrices is non-degenerate. -/
theorem matrixTraceForm_nondegenerate_so (h2 : IsUnit (2 : R)) :
    (Orthogonal.so n R).matrixTraceForm.Nondegenerate :=
  matrixTraceForm_nondegenerate_skewAdjoint 1 isUnit_one (.inl Matrix.transpose_one) h2

/-- The trace form of the indefinite orthogonal Lie algebra `so' p q R` is non-degenerate. -/
theorem matrixTraceForm_nondegenerate_so' (h2 : IsUnit (2 : R)) :
    (Orthogonal.so' p q R).matrixTraceForm.Nondegenerate := by
  refine matrixTraceForm_nondegenerate_skewAdjoint _ ?_ (.inl ?_) h2
  · refine IsUnit.of_mul_eq_one (Orthogonal.indefiniteDiagonal p q R) ?_
    rw [Orthogonal.indefiniteDiagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext (i | i) <;> simp
  · rw [Orthogonal.indefiniteDiagonal, Matrix.diagonal_transpose]

/-- The trace form of the symplectic Lie algebra `sp l R` is non-degenerate. -/
theorem matrixTraceForm_nondegenerate_sp (h2 : IsUnit (2 : R)) :
    (Symplectic.sp l R).matrixTraceForm.Nondegenerate := by
  refine matrixTraceForm_nondegenerate_skewAdjoint _ ?_ (.inr (Matrix.J_transpose l R)) h2
  refine IsUnit.of_mul_eq_one (-Matrix.J l R) ?_
  rw [Matrix.mul_neg, Matrix.J_squared, neg_neg]

/-- The trace form of the Lie algebra `typeD l R` is non-degenerate. -/
theorem matrixTraceForm_nondegenerate_typeD (h2 : IsUnit (2 : R)) :
    (Orthogonal.typeD l R).matrixTraceForm.Nondegenerate := by
  refine matrixTraceForm_nondegenerate_skewAdjoint _ ?_ (.inl ?_) h2
  · refine IsUnit.of_mul_eq_one (Orthogonal.JD l R) ?_
    simp [Orthogonal.JD, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  · simp [Orthogonal.JD, Matrix.fromBlocks_transpose]

/-- The trace form of the Lie algebra `typeB l R` is non-degenerate. -/
theorem matrixTraceForm_nondegenerate_typeB (h2 : IsUnit (2 : R)) :
    (Orthogonal.typeB l R).matrixTraceForm.Nondegenerate := by
  obtain ⟨c, hc, hc'⟩ := isUnit_iff_exists.mp h2
  refine matrixTraceForm_nondegenerate_skewAdjoint _ ?_ (.inl ?_) h2
  · refine IsUnit.of_mul_eq_one
      (Matrix.fromBlocks (c • (1 : Matrix Unit Unit R)) 0 0 (Orthogonal.JD l R)) ?_
    simp [Orthogonal.JB, Orthogonal.JD, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one, hc',
      smul_smul]
  · simp [Orthogonal.JB, Orthogonal.JD, Matrix.fromBlocks_transpose]

/-- The trace form of the special linear Lie algebra `sl n R` is non-degenerate if the size of
the matrices is invertible in `R`. -/
theorem matrixTraceForm_nondegenerate_sl (hn : IsUnit (Fintype.card n : R)) :
    (SpecialLinear.sl n R).matrixTraceForm.Nondegenerate := by
  have hrefl : LinearMap.IsRefl (SpecialLinear.sl n R).matrixTraceForm :=
    (matrixTraceForm_isSymm _).isRefl
  refine hrefl.nondegenerate_iff_separatingLeft.mpr fun X hX => ?_
  obtain ⟨c, hc, hc'⟩ := isUnit_iff_exists.mp hn
  have hXt : Matrix.trace (X : Matrix n n R) = 0 := X.2
  refine Subtype.ext (Matrix.eq_zero_of_forall_trace_mul_eq_zero fun Z => ?_)
  have hmem : Z - (c * Matrix.trace Z) • (1 : Matrix n n R) ∈ SpecialLinear.sl n R := by
    change Matrix.trace (Z - (c * Matrix.trace Z) • (1 : Matrix n n R)) = 0
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    rw [mul_right_comm, hc', one_mul, sub_self]
  have hZ := hX ⟨_, hmem⟩
  rwa [matrixTraceForm_apply, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, hXt, smul_zero, sub_zero] at hZ

end Classical

end LieSubalgebra
