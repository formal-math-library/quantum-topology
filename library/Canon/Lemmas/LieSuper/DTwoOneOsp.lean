import Canon.Lemmas.LieSuper.OspDim
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# `D(2,1;1)` is `osp(4|2)`

Over a commutative ring in which `2` is invertible and `-1` is a square, the Lie superalgebra
`D(2,1;α)` with `α = 1`, that is with parameters `(2, -1, -1)`, is isomorphic to `osp(4|2)`.

The isomorphism is the classical one.  The odd part of `osp(4|2)` is a symplectic plane `W₁` and
its even part is the tensor product `W₂ ⊗ W₃` of two symplectic planes with the symmetric form
`2 ω ⊗ ω`, for which `(e₀₀ + e₁₁) / 2`, `i (e₀₀ - e₁₁) / 2`, `(e₀₁ - e₁₀) / 2`, `i (e₀₁ + e₁₀) / 2`
is an orthonormal basis.  The first `sl(2)` acts on `W₁`, the other two act on `W₂ ⊗ W₃`, and a
tensor of `W₁ ⊗ W₂ ⊗ W₃` is a map from `W₂ ⊗ W₃` to `W₁` through the form.
-/

open Matrix

namespace LieSuperalgebraB

/-! ### The supercommutator of block matrices -/

section Blocks

variable {R : Type*} [CommRing R] {ι ι' κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype κ] [DecidableEq κ]

/-- The supercommutator of two matrices given by blocks, the first block of indices even and the
second odd. -/
theorem superCommutator_fromBlocks (A A' : Matrix ι ι R) (B B' : Matrix ι κ R)
    (C C' : Matrix κ ι R) (D D' : Matrix κ κ R) :
    LieSuper.superCommutator (parityPart (R := R) (blockParity ι κ)) (Matrix.fromBlocks A B C D)
        (Matrix.fromBlocks A' B' C' D') =
      Matrix.fromBlocks (A * A' - A' * A + (B * C' + B' * C)) (A * B' + B * D' - (A' * B + B' * D))
        (C * A' + D * C' - (C' * A + D' * C)) (D * D' - D' * D + (C * B' + C' * B)) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  ext (a | a) (b | b) <;> rw [superCommutator_matrix_apply] <;>
    simp [Fintype.sum_sum_type, blockParity, Matrix.mul_apply, Finset.sum_sub_distrib, h11,
      ZMod.val_one] <;> ring

/-- A change of basis of the even part commutes with the supercommutator. -/
theorem superCommutator_fromBlocks_conj {P : Matrix ι ι' R} {Q : Matrix ι' ι R} (hPQ : P * Q = 1)
    (A A' : Matrix ι ι R) (B B' : Matrix ι κ R) (C C' : Matrix κ ι R) (D D' : Matrix κ κ R) :
    LieSuper.superCommutator (parityPart (R := R) (blockParity ι' κ))
        (Matrix.fromBlocks (Q * A * P) (Q * B) (C * P) D)
        (Matrix.fromBlocks (Q * A' * P) (Q * B') (C' * P) D') =
      Matrix.fromBlocks (Q * (A * A' - A' * A + (B * C' + B' * C)) * P)
        (Q * (A * B' + B * D' - (A' * B + B' * D))) ((C * A' + D * C' - (C' * A + D' * C)) * P)
        (D * D' - D' * D + (C * B' + C' * B)) := by
  have h1 : ∀ X : Matrix ι ι' R, P * (Q * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have h2 : ∀ X : Matrix ι κ R, P * (Q * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  rw [superCommutator_fromBlocks]
  simp only [Matrix.mul_assoc, h1, h2, Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul,
    Matrix.add_mul]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- A matrix whose off-diagonal blocks vanish is even. -/
theorem fromBlocks_mem_parityPart_zero (A : Matrix ι ι R) (D : Matrix κ κ R) :
    Matrix.fromBlocks A 0 0 D ∈ parityPart (R := R) (blockParity ι κ) 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rintro (a | a) (b | b) h <;> simp [blockParity, h11] at h ⊢

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- A matrix whose diagonal blocks vanish is odd. -/
theorem fromBlocks_mem_parityPart_one (B : Matrix ι κ R) (C : Matrix κ ι R) :
    Matrix.fromBlocks 0 B C 0 ∈ parityPart (R := R) (blockParity ι κ) 1 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rintro (a | a) (b | b) h <;> simp [blockParity, h11] at h ⊢

end Blocks

/-! ### The isomorphism -/

section OspFourTwo

open scoped Kronecker

variable {R : Type*} [CommRing R]

/-- The two indices of the odd part of `osp(4|2)`, numbered `0` and `1`. -/
def oddIndex : Fin 1 ⊕ Fin 1 ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 0) (fun _ => 1)
  invFun := ![Sum.inl 0, Sum.inr 0]
  left_inv := by
    rintro (a | a) <;> simp [Subsingleton.elim a 0]
  right_inv := by
    intro r
    fin_cases r <;> rfl

/-- The bijection `oddIndex` sends the left index to `0`. -/
@[simp]
theorem oddIndex_inl (a : Fin 1) : oddIndex (Sum.inl a) = 0 :=
  rfl

/-- The bijection `oddIndex` sends the right index to `1`. -/
@[simp]
theorem oddIndex_inr (a : Fin 1) : oddIndex (Sum.inr a) = 1 :=
  rfl

/-- A `2 × 2` matrix as a matrix on the odd part of `osp(4|2)`. -/
def planeBlock (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R :=
  A.submatrix oddIndex oddIndex

/-- A tensor as a matrix whose rows are indexed by its first index and whose columns by its last
two. -/
def tensorRows (T : Tensor₃ R) : Matrix (Fin 1 ⊕ Fin 1) (Fin 2 × Fin 2) R :=
  Matrix.of fun s p => T (oddIndex s) p.1 p.2

/-- The matrix of `A ⊗ 1 + 1 ⊗ A'` on the tensor product of two planes. -/
def kronSum (A A' : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  A ⊗ₖ 1 + 1 ⊗ₖ A'

/-- Twice the Gram matrix of the tensor product of two symplectic planes. -/
def omegaTwo (R : Type*) [CommRing R] : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  (2 : R) • (symplecticTwo R ⊗ₖ symplecticTwo R)

/-- The map `planeBlock` carries a product of matrices to the product of their images. -/
theorem planeBlock_mul (A B : Matrix (Fin 2) (Fin 2) R) :
    planeBlock (A * B) = planeBlock A * planeBlock B :=
  (Matrix.submatrix_mul_equiv A B oddIndex oddIndex oddIndex).symm

/-- The map `kronSum` is additive: `kronSum (A + B) (A' + B') = kronSum A A' + kronSum B B'`. -/
theorem kronSum_add (A A' B B' : Matrix (Fin 2) (Fin 2) R) :
    kronSum (A + B) (A' + B') = kronSum A A' + kronSum B B' := by
  simp only [kronSum, Matrix.add_kronecker, Matrix.kronecker_add]
  abel

/-- The map `kronSum` commutes with the multiplication of both matrices by a scalar `c`. -/
theorem kronSum_smul (c : R) (A A' : Matrix (Fin 2) (Fin 2) R) :
    kronSum (c • A) (c • A') = c • kronSum A A' := by
  simp only [kronSum, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_add]

/-- `A ⊗ 1 + 1 ⊗ A'` is a homomorphism of Lie algebras. -/
theorem kronSum_lie (A A' B B' : Matrix (Fin 2) (Fin 2) R) :
    kronSum A A' * kronSum B B' - kronSum B B' * kronSum A A' =
      kronSum (A * B - B * A) (A' * B' - B' * A') := by
  ext ⟨j, k⟩ ⟨j', k'⟩
  fin_cases j <;> fin_cases k <;> fin_cases j' <;> fin_cases k' <;>
    simp [kronSum, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply] <;>
    ring

/-- The matrix `omegaTwo R` is symmetric. -/
theorem omegaTwo_transpose : (omegaTwo R)ᵀ = omegaTwo R := by
  ext ⟨j, k⟩ ⟨j', k'⟩
  fin_cases j <;> fin_cases k <;> fin_cases j' <;> fin_cases k' <;> simp [omegaTwo, symplecticTwo]

/-- The square of the matrix `omegaTwo R` is `4` times the identity matrix. -/
theorem omegaTwo_mul_self : omegaTwo R * omegaTwo R = (4 : R) • (1 : Matrix _ _ R) := by
  ext ⟨j, k⟩ ⟨j', k'⟩
  fin_cases j <;> fin_cases k <;> fin_cases j' <;> fin_cases k' <;>
    simp [omegaTwo, symplecticTwo, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    norm_num

/-- For matrices of trace zero, `A ⊗ 1 + 1 ⊗ A'` is skew for the form on the tensor product of two
symplectic planes. -/
theorem omegaTwo_mul_kronSum {A A' : Matrix (Fin 2) (Fin 2) R} (hA : A 0 0 + A 1 1 = 0)
    (hA' : A' 0 0 + A' 1 1 = 0) :
    omegaTwo R * kronSum A A' = -((kronSum A A')ᵀ * omegaTwo R) := by
  have h1 : A 1 1 = -A 0 0 := by linear_combination hA
  have h2 : A' 1 1 = -A' 0 0 := by linear_combination hA'
  ext ⟨j, k⟩ ⟨j', k'⟩
  fin_cases j <;> fin_cases k <;> fin_cases j' <;> fin_cases k' <;>
    simp [omegaTwo, kronSum, symplecticTwo, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply, h1, h2] <;> ring

/-- A matrix of trace zero is skew for the symplectic form of the plane. -/
theorem J_mul_planeBlock {A : Matrix (Fin 2) (Fin 2) R} (hA : A 0 0 + A 1 1 = 0) :
    Matrix.J (Fin 1) R * planeBlock A = -((planeBlock A)ᵀ * Matrix.J (Fin 1) R) := by
  have h1 : A 1 1 = -A 0 0 := by linear_combination hA
  ext (a | a) (b | b) <;>
    simp [Matrix.J, planeBlock, Matrix.mul_apply, Fintype.sum_sum_type, h1, Matrix.one_apply,
      eq_iff_true_of_subsingleton]

/-- The action of three matrices on a tensor, in terms of its rows. -/
theorem tensorRows_act (A₁ A₂ A₃ : Matrix (Fin 2) (Fin 2) R) (T : Tensor₃ R) :
    tensorRows (actFirst A₁ T + swapLeft (actFirst A₂ (swapLeft T)) +
        swapOuter (actFirst A₃ (swapOuter T))) =
      planeBlock A₁ * tensorRows T + tensorRows T * (kronSum A₂ A₃)ᵀ := by
  ext (a | a) ⟨j, k⟩ <;> fin_cases j <;> fin_cases k <;>
    simp [tensorRows, planeBlock, kronSum, actFirst_apply, swapLeft, swapOuter, Matrix.mul_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply] <;> ring

/-- The pairing of two tensors in the second and in the third index, in terms of their rows. -/
theorem tensorRows_pair_even (T U : Tensor₃ R) :
    ((tensorRows T)ᵀ * Matrix.J (Fin 1) R * tensorRows U +
        (tensorRows U)ᵀ * Matrix.J (Fin 1) R * tensorRows T) * omegaTwo R =
      kronSum (pairFirst (swapLeft T) (swapLeft U)) (pairFirst (swapOuter T) (swapOuter U)) := by
  ext ⟨j, k⟩ ⟨j', k'⟩
  fin_cases j <;> fin_cases k <;> fin_cases j' <;> fin_cases k' <;>
    simp [tensorRows, kronSum, omegaTwo, symplecticTwo, Matrix.J, pairFirst_apply_zero,
      pairFirst_apply_one, contractFirst_apply, swapLeft, swapOuter, Matrix.mul_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply] <;> ring

/-- The pairing of two tensors in the first index, in terms of their rows. -/
theorem tensorRows_pair_odd (T U : Tensor₃ R) :
    (tensorRows T * omegaTwo R * (tensorRows U)ᵀ + tensorRows U * omegaTwo R * (tensorRows T)ᵀ) *
        Matrix.J (Fin 1) R = -((1 + 1 : R) • planeBlock (pairFirst T U)) := by
  ext (a | a) (b | b) <;>
    simp [tensorRows, planeBlock, omegaTwo, symplecticTwo, Matrix.J, pairFirst_apply_zero,
      pairFirst_apply_one, contractFirst_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, eq_iff_true_of_subsingleton] <;>
    ring

variable [Invertible (2 : R)]

/-- The vectors `(e₀₀ + e₁₁) / 2`, `i (e₀₀ - e₁₁) / 2`, `(e₀₁ - e₁₀) / 2`, `i (e₀₁ + e₁₀) / 2` of
the tensor product of two planes, as the columns of a matrix.  When `i * i = -1` they are an
orthonormal basis for the form with Gram matrix `omegaTwo`. -/
def orthoBasis (i : R) : Matrix (Fin 2 × Fin 2) (Fin 4) R :=
  Matrix.of fun p a =>
    ⅟2 * ![![![1, i, 0, 0], ![0, 0, 1, i]], ![![0, 0, -1, i], ![1, -i, 0, 0]]] p.1 p.2 a

/-- When `i * i = -1`, the columns of `orthoBasis i` are orthonormal for the form with Gram matrix
`omegaTwo R`. -/
theorem orthoBasis_orthonormal {i : R} (hi : i * i = -1) :
    (orthoBasis i)ᵀ * omegaTwo R * orthoBasis i = 1 := by
  have h2 : (⅟2 : R) * 2 = 1 := invOf_mul_self 2
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [orthoBasis, omegaTwo, symplecticTwo, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;>
    linear_combination (-(i * i)) * h2 - hi

/-- When `i * i = -1`, the matrix `(orthoBasis i)ᵀ * omegaTwo R` is a right inverse of `orthoBasis
i`. -/
theorem orthoBasis_mul {i : R} (hi : i * i = -1) :
    orthoBasis i * ((orthoBasis i)ᵀ * omegaTwo R) = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv finProdFinEquiv).2 (orthoBasis_orthonormal hi)

/-- The matrix of `osp(4|2)` that an element of `D(2,1;1)` gives: the first `sl(2)` acts on the
odd plane, the other two act on the four even basis vectors `orthoBasis i` of the tensor product
of two planes, and the tensor is a map from the even to the odd part. -/
def dTwoOneToOsp (i : R) :
    DTwoOneSpace R →ₗ[R] Matrix (Fin 4 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 4 ⊕ (Fin 1 ⊕ Fin 1)) R where
  toFun X := Matrix.fromBlocks
    ((orthoBasis i)ᵀ * omegaTwo R * kronSum X.1.2.1 X.1.2.2 * orthoBasis i)
    ((orthoBasis i)ᵀ * omegaTwo R * -((tensorRows X.2)ᵀ * Matrix.J (Fin 1) R))
    (tensorRows X.2 * omegaTwo R * orthoBasis i) (planeBlock X.1.1)
  map_add' X Y := by
    have h1 : tensorRows (X + Y).2 = tensorRows X.2 + tensorRows Y.2 := rfl
    have h2 : planeBlock (X + Y).1.1 = planeBlock X.1.1 + planeBlock Y.1.1 := rfl
    have h3 : kronSum (X + Y).1.2.1 (X + Y).1.2.2 =
        kronSum X.1.2.1 X.1.2.2 + kronSum Y.1.2.1 Y.1.2.2 := kronSum_add _ _ _ _
    rw [h1, h2, h3, Matrix.fromBlocks_add]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add, neg_add]
  map_smul' c X := by
    have h1 : tensorRows (c • X).2 = c • tensorRows X.2 := rfl
    have h2 : planeBlock (c • X).1.1 = c • planeBlock X.1.1 := rfl
    have h3 : kronSum (c • X).1.2.1 (c • X).1.2.2 = c • kronSum X.1.2.1 X.1.2.2 :=
      kronSum_smul _ _ _
    rw [h1, h2, h3, RingHom.id_apply, Matrix.fromBlocks_smul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul, ← smul_neg]

/-- The value of `dTwoOneToOsp i` at `X` is the block matrix whose even block is built from the
second and the third matrix of `X`, whose odd block is the first matrix of `X`, and whose other two
blocks are built from the tensor of `X`. -/
theorem dTwoOneToOsp_apply (i : R) (X : DTwoOneSpace R) :
    dTwoOneToOsp i X = Matrix.fromBlocks
      ((orthoBasis i)ᵀ * omegaTwo R * kronSum X.1.2.1 X.1.2.2 * orthoBasis i)
      ((orthoBasis i)ᵀ * omegaTwo R * -((tensorRows X.2)ᵀ * Matrix.J (Fin 1) R))
      (tensorRows X.2 * omegaTwo R * orthoBasis i) (planeBlock X.1.1) :=
  rfl

/-- The matrix of an element of `D(2,1;1)` preserves the form of `osp(4|2)`. -/
theorem dTwoOneToOsp_mem (i : R) {X : DTwoOneSpace R} (hX : X ∈ dTwoOneSubmodule R) :
    dTwoOneToOsp i X ∈ ospSubmodule R 4 1 := by
  obtain ⟨h1, h2, h3⟩ := mem_dTwoOneSubmodule.1 hX
  rw [dTwoOneToOsp_apply, fromBlocks_mem_ospSubmodule_iff]
  have hM : (kronSum X.1.2.1 X.1.2.2)ᵀ * omegaTwo R = -(omegaTwo R * kronSum X.1.2.1 X.1.2.2) := by
    rw [omegaTwo_mul_kronSum h2 h3, neg_neg]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, omegaTwo_transpose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ (omegaTwo R), hM, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · simp only [Matrix.transpose_mul, omegaTwo_transpose, Matrix.mul_neg, Matrix.mul_assoc]
  · rw [J_mul_planeBlock h1, Matrix.transpose_neg, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.J_transpose, Matrix.neg_mul, neg_neg, J_mul_planeBlock h1]

/-- The matrix of the bracket of two elements of `D(2,1;1)` is the supercommutator of their
matrices. -/
theorem dTwoOneToOsp_bracket {i : R} (hi : i * i = -1) {X Y : DTwoOneSpace R}
    (hX : X ∈ dTwoOneSubmodule R) (hY : Y ∈ dTwoOneSubmodule R) :
    dTwoOneToOsp i (dTwoOneBracket (1 + 1) (-1) (-1) X Y) =
      LieSuper.superCommutator (parityPart (R := R) (blockParity (Fin 4) (Fin 1 ⊕ Fin 1)))
        (dTwoOneToOsp i X) (dTwoOneToOsp i Y) := by
  obtain ⟨hX1, hX2, hX3⟩ := mem_dTwoOneSubmodule.1 hX
  obtain ⟨hY1, hY2, hY3⟩ := mem_dTwoOneSubmodule.1 hY
  have hMX : (kronSum X.1.2.1 X.1.2.2)ᵀ * omegaTwo R = -(omegaTwo R * kronSum X.1.2.1 X.1.2.2) := by
    rw [omegaTwo_mul_kronSum hX2 hX3, neg_neg]
  have hMY : (kronSum Y.1.2.1 Y.1.2.2)ᵀ * omegaTwo R = -(omegaTwo R * kronSum Y.1.2.1 Y.1.2.2) := by
    rw [omegaTwo_mul_kronSum hY2 hY3, neg_neg]
  have hA : kronSum (dTwoOneBracket (1 + 1) (-1) (-1) X Y).1.2.1
        (dTwoOneBracket (1 + 1) (-1) (-1) X Y).1.2.2 =
      kronSum X.1.2.1 X.1.2.2 * kronSum Y.1.2.1 Y.1.2.2 -
          kronSum Y.1.2.1 Y.1.2.2 * kronSum X.1.2.1 X.1.2.2 +
        (-((tensorRows X.2)ᵀ * Matrix.J (Fin 1) R) * (tensorRows Y.2 * omegaTwo R) +
          -((tensorRows Y.2)ᵀ * Matrix.J (Fin 1) R) * (tensorRows X.2 * omegaTwo R)) := by
    change kronSum (_ + (-1 : R) • _) (_ + (-1 : R) • _) = _
    rw [kronSum_add, kronSum_smul, ← kronSum_lie, ← tensorRows_pair_even]
    simp only [Matrix.add_mul, Matrix.mul_assoc, Matrix.neg_mul, neg_one_smul, neg_add]
  have hT : tensorRows (dTwoOneBracket (1 + 1) (-1) (-1) X Y).2 =
      planeBlock X.1.1 * tensorRows Y.2 + tensorRows Y.2 * (kronSum X.1.2.1 X.1.2.2)ᵀ -
        (planeBlock Y.1.1 * tensorRows X.2 + tensorRows X.2 * (kronSum Y.1.2.1 Y.1.2.2)ᵀ) := by
    rw [← tensorRows_act, ← tensorRows_act]
    rfl
  have hB : -((tensorRows (dTwoOneBracket (1 + 1) (-1) (-1) X Y).2)ᵀ * Matrix.J (Fin 1) R) =
      kronSum X.1.2.1 X.1.2.2 * -((tensorRows Y.2)ᵀ * Matrix.J (Fin 1) R) +
          -((tensorRows X.2)ᵀ * Matrix.J (Fin 1) R) * planeBlock Y.1.1 -
        (kronSum Y.1.2.1 Y.1.2.2 * -((tensorRows X.2)ᵀ * Matrix.J (Fin 1) R) +
          -((tensorRows Y.2)ᵀ * Matrix.J (Fin 1) R) * planeBlock X.1.1) := by
    rw [hT]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, J_mul_planeBlock hX1,
      J_mul_planeBlock hY1, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.sub_mul, Matrix.add_mul, neg_neg]
    abel
  have hC : tensorRows (dTwoOneBracket (1 + 1) (-1) (-1) X Y).2 * omegaTwo R =
      tensorRows X.2 * omegaTwo R * kronSum Y.1.2.1 Y.1.2.2 +
          planeBlock X.1.1 * (tensorRows Y.2 * omegaTwo R) -
        (tensorRows Y.2 * omegaTwo R * kronSum X.1.2.1 X.1.2.2 +
          planeBlock Y.1.1 * (tensorRows X.2 * omegaTwo R)) := by
    rw [hT]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc, hMX, hMY, Matrix.mul_neg]
    abel
  have hD : planeBlock (dTwoOneBracket (1 + 1) (-1) (-1) X Y).1.1 =
      planeBlock X.1.1 * planeBlock Y.1.1 - planeBlock Y.1.1 * planeBlock X.1.1 +
        (tensorRows X.2 * omegaTwo R * -((tensorRows Y.2)ᵀ * Matrix.J (Fin 1) R) +
          tensorRows Y.2 * omegaTwo R * -((tensorRows X.2)ᵀ * Matrix.J (Fin 1) R)) := by
    have h := tensorRows_pair_odd X.2 Y.2
    change planeBlock (X.1.1 * Y.1.1) - planeBlock (Y.1.1 * X.1.1) +
      (1 + 1 : R) • planeBlock (pairFirst X.2 Y.2) = _
    rw [planeBlock_mul, planeBlock_mul, neg_eq_iff_eq_neg.mp h.symm]
    simp only [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_neg, neg_add]
  rw [dTwoOneToOsp_apply, dTwoOneToOsp_apply, dTwoOneToOsp_apply,
    superCommutator_fromBlocks_conj (orthoBasis_mul hi), hA, hB, hC, hD]

/-- Two matrices of trace zero with `A ⊗ 1 + 1 ⊗ A' = 0` are zero. -/
theorem eq_zero_of_kronSum_eq_zero {A A' : Matrix (Fin 2) (Fin 2) R} (hA : A 0 0 + A 1 1 = 0)
    (hA' : A' 0 0 + A' 1 1 = 0) (h : kronSum A A' = 0) : A = 0 ∧ A' = 0 := by
  have key : ∀ p q, kronSum A A' p q = 0 := fun p q => by rw [h]; rfl
  have h2 : (⅟2 : R) * 2 = 1 := invOf_mul_self 2
  have e1 := key (0, 0) (0, 0)
  have e2 := key (0, 1) (0, 1)
  have e4 := key (0, 0) (1, 0)
  have e5 := key (1, 0) (0, 0)
  have e6 := key (0, 0) (0, 1)
  have e7 := key (0, 1) (0, 0)
  simp [kronSum] at e1 e2 e4 e5 e6 e7
  have a00 : A 0 0 = 0 := by linear_combination ⅟2 * e1 + ⅟2 * e2 - ⅟2 * hA' - A 0 0 * h2
  have a11 : A 1 1 = 0 := by linear_combination hA - a00
  have b00 : A' 0 0 = 0 := by linear_combination e1 - a00
  have b11 : A' 1 1 = 0 := by linear_combination hA' - b00
  constructor <;> ext j k <;> fin_cases j <;> fin_cases k <;> simp [*]

/-- Only zero has the zero matrix. -/
theorem eq_zero_of_dTwoOneToOsp_eq_zero {i : R} (hi : i * i = -1) {X : DTwoOneSpace R}
    (hX : X ∈ dTwoOneSubmodule R) (h : dTwoOneToOsp i X = 0) : X = 0 := by
  obtain ⟨-, h2, h3⟩ := mem_dTwoOneSubmodule.1 hX
  rw [dTwoOneToOsp_apply, ← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj] at h
  obtain ⟨hA, -, hC, hD⟩ := h
  have hPQ := orthoBasis_mul hi
  have hM : kronSum X.1.2.1 X.1.2.2 = 0 :=
    calc kronSum X.1.2.1 X.1.2.2
        = orthoBasis i * ((orthoBasis i)ᵀ * omegaTwo R) * kronSum X.1.2.1 X.1.2.2 *
            (orthoBasis i * ((orthoBasis i)ᵀ * omegaTwo R)) := by
          rw [hPQ, Matrix.one_mul, Matrix.mul_one]
      _ = orthoBasis i * ((orthoBasis i)ᵀ * omegaTwo R * kronSum X.1.2.1 X.1.2.2 * orthoBasis i) *
            ((orthoBasis i)ᵀ * omegaTwo R) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hA, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨hA₂, hA₃⟩ := eq_zero_of_kronSum_eq_zero h2 h3 hM
  have hT : tensorRows X.2 = 0 := by
    have h4 : (⅟2 * ⅟2 * 4 : R) = 1 := by
      linear_combination (⅟2 * 2 + 1) * invOf_mul_self (2 : R)
    have e : tensorRows X.2 * omegaTwo R = 0 :=
      calc tensorRows X.2 * omegaTwo R
          = tensorRows X.2 * omegaTwo R * orthoBasis i * ((orthoBasis i)ᵀ * omegaTwo R) := by
            rw [Matrix.mul_assoc _ (orthoBasis i), hPQ, Matrix.mul_one]
        _ = 0 := by rw [hC, Matrix.zero_mul]
    calc tensorRows X.2 = (⅟2 * ⅟2 : R) • (tensorRows X.2 * omegaTwo R * omegaTwo R) := by
          rw [Matrix.mul_assoc, omegaTwo_mul_self, Matrix.mul_smul, Matrix.mul_one, smul_smul, h4,
            one_smul]
      _ = 0 := by rw [e, Matrix.zero_mul, smul_zero]
  refine Prod.ext (Prod.ext ?_ (Prod.ext hA₂ hA₃)) ?_
  · ext r r'
    have := congrFun (congrFun hD (oddIndex.symm r)) (oddIndex.symm r')
    simpa [planeBlock] using this
  · funext r j k
    have := congrFun (congrFun hT (oddIndex.symm r)) (j, k)
    simpa [tensorRows] using this

/-- Every skew-symmetric matrix of size `4` is the matrix of `A ⊗ 1 + 1 ⊗ A'` in the basis
`orthoBasis i`, for two matrices `A`, `A'` of trace zero. -/
theorem exists_kronSum_eq {i : R} (hi : i * i = -1) (S : Matrix (Fin 4) (Fin 4) R) :
    ∃ A A' : Matrix (Fin 2) (Fin 2) R, A 0 0 + A 1 1 = 0 ∧ A' 0 0 + A' 1 1 = 0 ∧
      (orthoBasis i)ᵀ * omegaTwo R * kronSum A A' * orthoBasis i = S - Sᵀ := by
  have h2 : (⅟2 : R) * 2 = 1 := invOf_mul_self 2
  refine ⟨!![-(i * ⅟2 * (S 0 1 - S 1 0 + (S 2 3 - S 3 2))),
      ⅟2 * (-(i * (S 0 3 - S 3 0 + (S 1 2 - S 2 1))) + (S 1 3 - S 3 1 - (S 0 2 - S 2 0)));
      ⅟2 * (-(i * (S 0 3 - S 3 0 + (S 1 2 - S 2 1))) - (S 1 3 - S 3 1 - (S 0 2 - S 2 0))),
      i * ⅟2 * (S 0 1 - S 1 0 + (S 2 3 - S 3 2))],
    !![-(i * ⅟2 * (S 0 1 - S 1 0 - (S 2 3 - S 3 2))),
      ⅟2 * (-(i * (S 0 3 - S 3 0 - (S 1 2 - S 2 1))) + (S 0 2 - S 2 0 + (S 1 3 - S 3 1)));
      ⅟2 * (-(i * (S 0 3 - S 3 0 - (S 1 2 - S 2 1))) - (S 0 2 - S 2 0 + (S 1 3 - S 3 1))),
      i * ⅟2 * (S 0 1 - S 1 0 - (S 2 3 - S 3 2))], by simp, by simp, ?_⟩
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [orthoBasis, omegaTwo, kronSum, symplecticTwo, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply] <;> grind

/-- Every matrix of `osp(4|2)` is the matrix of an element of `D(2,1;1)`. -/
theorem exists_dTwoOneToOsp_eq {i : R} (hi : i * i = -1)
    {N : Matrix (Fin 4 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 4 ⊕ (Fin 1 ⊕ Fin 1)) R}
    (hN : N ∈ ospSubmodule R 4 1) : ∃ X ∈ dTwoOneSubmodule R, dTwoOneToOsp i X = N := by
  have h2 : (⅟2 : R) * 2 = 1 := invOf_mul_self 2
  have h4 : (⅟2 * ⅟2 * 4 : R) = 1 := by linear_combination (⅟2 * 2 + 1) * h2
  rw [← Matrix.fromBlocks_toBlocks N] at hN ⊢
  obtain ⟨hA, hB, hD⟩ := (fromBlocks_mem_ospSubmodule_iff 4 1 _ _ _ _).1 hN
  obtain ⟨A₂, A₃, t₂, t₃, hE⟩ := exists_kronSum_eq hi ((⅟2 : R) • N.toBlocks₁₁)
  have hE' : (orthoBasis i)ᵀ * omegaTwo R * kronSum A₂ A₃ * orthoBasis i = N.toBlocks₁₁ := by
    have h1 : (⅟2 + ⅟2 : R) = 1 := by linear_combination h2
    rw [hE, Matrix.transpose_smul, hA, smul_neg, sub_neg_eq_add, ← add_smul, h1, one_smul]
  let W : Matrix (Fin 1 ⊕ Fin 1) (Fin 2 × Fin 2) R :=
    (⅟2 * ⅟2 : R) • (N.toBlocks₂₁ * ((orthoBasis i)ᵀ * omegaTwo R) * omegaTwo R)
  let T : Tensor₃ R := fun r j k => W (oddIndex.symm r) (j, k)
  have hT : tensorRows T = W := by
    ext s ⟨j, k⟩
    simp [tensorRows, T]
  have hC : tensorRows T * omegaTwo R * orthoBasis i = N.toBlocks₂₁ := by
    rw [hT, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc _ (omegaTwo R) (omegaTwo R),
      omegaTwo_mul_self, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul, h4, one_smul,
      Matrix.mul_assoc, orthoBasis_orthonormal hi, Matrix.mul_one]
  have hB' : (orthoBasis i)ᵀ * omegaTwo R * -((tensorRows T)ᵀ * Matrix.J (Fin 1) R) =
      N.toBlocks₁₂ := by
    rw [hB, ← hC]
    simp only [Matrix.transpose_mul, omegaTwo_transpose, Matrix.mul_neg, Matrix.mul_assoc]
  have hD' : planeBlock (N.toBlocks₂₂.submatrix oddIndex.symm oddIndex.symm) = N.toBlocks₂₂ := by
    simp [planeBlock]
  have t₁ : (N.toBlocks₂₂.submatrix oddIndex.symm oddIndex.symm) 0 0 +
      (N.toBlocks₂₂.submatrix oddIndex.symm oddIndex.symm) 1 1 = 0 := by
    have h := congrFun (congrFun hD (Sum.inl 0)) (Sum.inr 0)
    simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at h
    change N.toBlocks₂₂ (Sum.inl 0) (Sum.inl 0) + N.toBlocks₂₂ (Sum.inr 0) (Sum.inr 0) = 0
    linear_combination h
  refine ⟨((N.toBlocks₂₂.submatrix oddIndex.symm oddIndex.symm, A₂, A₃), T),
    mem_dTwoOneSubmodule.2 ⟨t₁, t₂, t₃⟩, ?_⟩
  rw [dTwoOneToOsp_apply, Matrix.fromBlocks_inj]
  exact ⟨hE', hB', hC, hD'⟩

/-- The Lie superalgebra `osp(4|2)` is `D(2,1;1)`, over a commutative ring in which `2` is
invertible and `-1` is the square of `i`. -/
theorem ospFourTwo_isDTwoOneAlpha {i : R} (hi : i * i = -1) :
    (ofSubmodule (parityPart (R := R) (blockParity (Fin 4) (Fin 1 ⊕ Fin 1))) (ospSubmodule R 4 1)
      (ospSubmodule_closed R 4 1) (ospSubmodule_graded R 4 1)).IsDTwoOneAlpha 1 := by
  refine ⟨fun x _ y _ => dTwoOneBracket_mem _ _ _ x y, dTwoOneSubmodule_graded,
    (dTwoOneToOsp i).restrict (fun x hx => dTwoOneToOsp_mem i hx), ?_, ?_, ?_, ?_⟩
  · rintro ⟨N, hN⟩
    obtain ⟨X, hX, rfl⟩ := exists_dTwoOneToOsp_eq hi hN
    exact ⟨⟨X, hX⟩, rfl⟩
  · intro x
    rw [Submodule.mem_bot]
    constructor
    · intro h
      exact eq_zero_of_dTwoOneToOsp_eq_zero hi x.2 (congrArg Subtype.val h)
    · intro h
      apply Subtype.ext
      change dTwoOneToOsp i x.1 = 0
      rw [h, map_zero]
  · intro j x hx
    change dTwoOneToOsp i x.1 ∈ parityPart _ j
    have h0 : tensorRows (0 : Tensor₃ R) = 0 := rfl
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl
    · rw [mem_dTwoOnePart_zero] at hx
      rw [dTwoOneToOsp_apply, hx, h0]
      simpa using fromBlocks_mem_parityPart_zero _ _
    · rw [mem_dTwoOnePart_one] at hx
      rw [dTwoOneToOsp_apply, hx]
      simpa [kronSum, planeBlock] using fromBlocks_mem_parityPart_one _ _
  · intro x y z hz
    apply Subtype.ext
    change dTwoOneToOsp i z.1 = LieSuper.superCommutator _ (dTwoOneToOsp i x.1) (dTwoOneToOsp i y.1)
    rw [hz]
    exact dTwoOneToOsp_bracket hi x.2 y.2

/-- Over a commutative ring in which `2` is invertible and `-1` is a square, a Lie superalgebra is
`D(2,1;1)` exactly when it is `osp(4|2)`. -/
theorem isDTwoOneAlpha_one_iff_isOsp {i : R} (hi : i * i = -1) {L : Type*} [AddCommGroup L]
    [Module R L] (g : LieSuperalgebraB R L) : g.IsDTwoOneAlpha 1 ↔ g.IsOsp 4 2 := by
  have hO := ofSubmodule_isSubquotientOf (parityPart (R := R) (blockParity (Fin 4) (Fin 1 ⊕ Fin 1)))
    (ospSubmodule R 4 1) (ospSubmodule_closed R 4 1) (ospSubmodule_graded R 4 1)
  have hD := ospFourTwo_isDTwoOneAlpha hi
  constructor
  · intro h
    exact ⟨1, rfl, IsSubquotientOf.of_isIsomorphic hO (IsSubquotientOf.isIsomorphic hD h)⟩
  · rintro ⟨k, hk, h⟩
    obtain rfl : k = 1 := by omega
    exact IsSubquotientOf.of_isIsomorphic hD (IsSubquotientOf.isIsomorphic hO h)

end OspFourTwo

end LieSuperalgebraB
