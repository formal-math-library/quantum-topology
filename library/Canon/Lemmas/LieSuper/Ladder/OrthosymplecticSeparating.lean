import Canon.Lemmas.LieSuper.SupertraceForm
import Canon.Lemmas.LieSuper.OspDim

/-!
# The supertrace form of `osp(m|2n)` is non-degenerate

For a matrix `X` of `osp(m|2n)` and an arbitrary matrix `N` with blocks `A'`, `B'`, `C'`, `D'`,
the matrix `N♮` with blocks `A' - A'ᵀ`, `B' - C'ᵀ J`, `C' - J B'ᵀ`, `D' + J D'ᵀ J` lies in
`osp(m|2n)` and `sTr (X N♮) = 2 sTr (X N)`. Hence a matrix of `osp(m|2n)` that is orthogonal to
`osp(m|2n)` for the supertrace form is orthogonal to all matrices, and it is zero when `2` is
not a zero divisor.

## Main results

* `Matrix.supertrace_mul_single`: `sTr (M E_ba) = (-1)^|a| M a b`.
* `LieSuperalgebraB.supertrace_mul_ospSkew`: `sTr (X N♮) = 2 sTr (X N)` for `X` in `osp(m|2n)`.
* `LieSuperalgebraB.supertraceFormOn_ospSubmodule_separating`: the supertrace form on
  `osp(m|2n)` has no kernel.
-/

open Matrix

namespace Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The supertrace of the product of a matrix `M` with a matrix unit: `sTr (M E_ba) = ± M a b`,
with the sign of the degree of `a`. -/
theorem supertrace_mul_single (ε : ι → ZMod 2) (M : Matrix ι ι R) (a b : ι) (c : R) :
    supertrace ε (M * single b a c) = (-1 : R) ^ (ε a).val * (M a b * c) := by
  rw [supertrace_apply, Finset.sum_eq_single a]
  · rw [mul_single_apply_same]
  · intro d _ hd
    rw [mul_single_apply_of_ne (hbj := hd), mul_zero]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

end Matrix

namespace LieSuperalgebraB

variable {R : Type*} [CommRing R]

/-- The supertrace of a matrix in four blocks, for the degrees that make the first block even
and the last block odd, is the trace of the first block minus the trace of the last. -/
theorem supertrace_fromBlocks_blockParity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R) (D : Matrix κ κ R) :
    supertrace (blockParity ι κ) (fromBlocks A B C D) = A.trace - D.trace := by
  rw [supertrace_apply, Fintype.sum_sum_type]
  simp [blockParity, Matrix.trace, ZMod.val_one, sub_eq_add_neg]

variable (m n : ℕ)

/-- The matrix with blocks `A' - A'ᵀ`, `B' - C'ᵀ J`, `C' - J B'ᵀ`, `D' + J D'ᵀ J` made from
arbitrary blocks `A'`, `B'`, `C'`, `D'` preserves the form of `osp(m|2n)`. -/
theorem fromBlocks_ospSkew_mem (A' : Matrix (Fin m) (Fin m) R)
    (B' : Matrix (Fin m) (Fin n ⊕ Fin n) R) (C' : Matrix (Fin n ⊕ Fin n) (Fin m) R)
    (D' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    fromBlocks (A' - A'ᵀ) (B' - C'ᵀ * J (Fin n) R) (C' - J (Fin n) R * B'ᵀ)
      (D' + J (Fin n) R * D'ᵀ * J (Fin n) R) ∈ ospSubmodule R m n := by
  have hJT : (J (Fin n) R)ᵀ = -J (Fin n) R := J_transpose _ _
  have hJJ : J (Fin n) R * J (Fin n) R = -1 := J_squared _ _
  refine (fromBlocks_mem_ospSubmodule_iff m n _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · rw [transpose_sub, transpose_transpose, neg_sub]
  · rw [transpose_sub, transpose_mul, transpose_transpose, hJT, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.neg_mul, hJJ, neg_neg, Matrix.mul_one, neg_sub]
  · rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJJ, Matrix.neg_mul,
      Matrix.one_mul, Matrix.neg_mul, transpose_add, transpose_mul, transpose_neg,
      transpose_mul, transpose_transpose, hJT, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      add_comm]

/-- For a matrix `X` of `osp(m|2n)` with blocks `A`, `B`, `C`, `D` and arbitrary blocks `A'`,
`B'`, `C'`, `D'` of a matrix `N`, the supertrace of the product of `X` with the matrix of
`osp(m|2n)` with blocks `A' - A'ᵀ`, `B' - C'ᵀ J`, `C' - J B'ᵀ`, `D' + J D'ᵀ J` is twice the
supertrace of `X N`. -/
theorem supertrace_mul_ospSkew {A : Matrix (Fin m) (Fin m) R}
    {B : Matrix (Fin m) (Fin n ⊕ Fin n) R} {C : Matrix (Fin n ⊕ Fin n) (Fin m) R}
    {D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R}
    (hX : fromBlocks A B C D ∈ ospSubmodule R m n) (A' : Matrix (Fin m) (Fin m) R)
    (B' : Matrix (Fin m) (Fin n ⊕ Fin n) R) (C' : Matrix (Fin n ⊕ Fin n) (Fin m) R)
    (D' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    supertrace (blockParity (Fin m) (Fin n ⊕ Fin n)) (fromBlocks A B C D *
        fromBlocks (A' - A'ᵀ) (B' - C'ᵀ * J (Fin n) R) (C' - J (Fin n) R * B'ᵀ)
          (D' + J (Fin n) R * D'ᵀ * J (Fin n) R)) =
      2 * supertrace (blockParity (Fin m) (Fin n ⊕ Fin n))
        (fromBlocks A B C D * fromBlocks A' B' C' D') := by
  obtain ⟨hA, hB, hD⟩ := (fromBlocks_mem_ospSubmodule_iff m n A B C D).1 hX
  have hJT : (J (Fin n) R)ᵀ = -J (Fin n) R := J_transpose _ _
  have hJJ : J (Fin n) R * J (Fin n) R = -1 := J_squared _ _
  -- the four blocks, one at a time
  have e1 : (A * A'ᵀ).trace = -(A * A').trace := by
    rw [← trace_transpose, transpose_mul, transpose_transpose, hA, Matrix.mul_neg, trace_neg,
      trace_mul_comm]
  have hBJ : B * J (Fin n) R = Cᵀ := by
    rw [hB, Matrix.neg_mul, Matrix.mul_assoc, hJJ, Matrix.mul_neg, Matrix.mul_one, neg_neg]
  have e2 : (B * (J (Fin n) R * B'ᵀ)).trace = (C * B').trace := by
    rw [← Matrix.mul_assoc, hBJ, ← transpose_mul, trace_transpose, trace_mul_comm]
  have e3 : (C * (C'ᵀ * J (Fin n) R)).trace = (B * C').trace := by
    rw [hB, ← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, hJT,
      trace_mul_comm]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hJD : J (Fin n) R * Dᵀ * J (Fin n) R = D := by
    have h1 : Dᵀ * J (Fin n) R = -(J (Fin n) R * D) := by
      rw [← hD, transpose_mul, hJT, Matrix.mul_neg, neg_neg]
    rw [Matrix.mul_assoc, h1, Matrix.mul_neg, ← Matrix.mul_assoc, hJJ, Matrix.neg_mul,
      Matrix.one_mul, neg_neg]
  have e4 : (D * (J (Fin n) R * D'ᵀ * J (Fin n) R)).trace = (D * D').trace :=
    calc (D * (J (Fin n) R * D'ᵀ * J (Fin n) R)).trace
        = (J (Fin n) R * (D' * (J (Fin n) R * Dᵀ))).trace := by
          rw [← trace_transpose]
          simp only [transpose_mul, transpose_transpose, hJT, Matrix.neg_mul, Matrix.mul_neg,
            neg_neg, Matrix.mul_assoc]
      _ = (D' * (J (Fin n) R * Dᵀ * J (Fin n) R)).trace := by
          rw [trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = (D * D').trace := by rw [hJD, trace_mul_comm]
  rw [fromBlocks_multiply, fromBlocks_multiply, supertrace_fromBlocks_blockParity,
    supertrace_fromBlocks_blockParity]
  simp only [trace_add, trace_sub, Matrix.mul_sub, Matrix.mul_add, e1, e2, e3, e4]
  ring

/-- A matrix of `osp(m|2n)` whose supertrace form with every matrix of `osp(m|2n)` vanishes is
zero, over a commutative ring in which `2` is not a zero divisor: the supertrace form of
`osp(m|2n)` has no kernel. -/
theorem supertraceFormOn_ospSubmodule_separating [NoZeroDivisors R] [NeZero (2 : R)]
    (X : ospSubmodule R m n)
    (hX : ∀ Y : ospSubmodule R m n,
      supertraceFormOn (blockParity (Fin m) (Fin n ⊕ Fin n)) (ospSubmodule R m n) X Y = 0) :
    X = 0 := by
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  have hmem : fromBlocks X.1.toBlocks₁₁ X.1.toBlocks₁₂ X.1.toBlocks₂₁ X.1.toBlocks₂₂ ∈
      ospSubmodule R m n := by
    rw [fromBlocks_toBlocks]
    exact X.2
  set N : Matrix (Fin m ⊕ (Fin n ⊕ Fin n)) (Fin m ⊕ (Fin n ⊕ Fin n)) R := single b a 1
  have h1 := supertrace_mul_ospSkew m n hmem N.toBlocks₁₁ N.toBlocks₁₂ N.toBlocks₂₁ N.toBlocks₂₂
  have h2 := hX ⟨_, fromBlocks_ospSkew_mem m n N.toBlocks₁₁ N.toBlocks₁₂ N.toBlocks₂₁
    N.toBlocks₂₂⟩
  rw [supertraceFormOn_apply] at h2
  rw [fromBlocks_toBlocks] at h1
  rw [h2, fromBlocks_toBlocks, supertrace_mul_single, mul_one] at h1
  have h3 : (-1 : R) ^ (blockParity (Fin m) (Fin n ⊕ Fin n) a).val * X.1 a b = 0 :=
    (mul_eq_zero.1 h1.symm).resolve_left (NeZero.ne 2)
  change X.1 a b = 0
  rcases neg_one_pow_eq_or R (blockParity (Fin m) (Fin n ⊕ Fin n) a).val with h | h <;>
    rw [h] at h3 <;> simpa using h3

end LieSuperalgebraB
