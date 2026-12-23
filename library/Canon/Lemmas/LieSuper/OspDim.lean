import Canon.Lemmas.LieSuper.Classical
import Canon.Lemmas.LieSuper.SkewDim

/-!
# The dimension of `osp(m|2n)`

A matrix with blocks `A`, `B`, `C`, `D` lies in `LieSuperalgebraB.ospSubmodule` exactly when `A` is
skew-symmetric, `J D` is symmetric and `B = -Cᵀ J`.  Hence the space of these matrices is
isomorphic to the product of the skew-symmetric matrices of size `m`, the symmetric matrices of
size `2n` and the matrices with `2n` rows and `m` columns, and its dimension is
`m (m - 1) / 2 + n (2n + 1) + 2 m n`.
-/

open Matrix

namespace LieSuperalgebraB

/-- A matrix with blocks `A`, `B`, `C`, `D` preserves the form of `osp(m|2n)` in the graded sense
exactly when `A` is skew-symmetric, `J D` is symmetric and `B = -Cᵀ J`. -/
theorem fromBlocks_mem_ospSubmodule_iff {R : Type*} [CommRing R] (m n : ℕ)
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin m) (Fin n ⊕ Fin n) R)
    (C : Matrix (Fin n ⊕ Fin n) (Fin m) R) (D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix.fromBlocks A B C D ∈ ospSubmodule R m n ↔
      Aᵀ = -A ∧ B = -(Cᵀ * Matrix.J (Fin n) R) ∧
        (Matrix.J (Fin n) R * D)ᵀ = Matrix.J (Fin n) R * D := by
  have h1 : (Matrix.fromBlocks A B C D)ᵀ * ospForm R m n =
      Matrix.fromBlocks Aᵀ (Cᵀ * Matrix.J (Fin n) R) Bᵀ (Dᵀ * Matrix.J (Fin n) R) := by
    simp [ospForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  have h2 : ospForm R m n * Matrix.fromBlocks A B C D =
      Matrix.fromBlocks A B (Matrix.J (Fin n) R * C) (Matrix.J (Fin n) R * D) := by
    simp [ospForm, Matrix.fromBlocks_multiply]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hJ : (Matrix.J (Fin n) R)ᵀ = -Matrix.J (Fin n) R := Matrix.J_transpose _ _
  change (∀ a b, ((Matrix.fromBlocks A B C D)ᵀ * ospForm R m n) a b + _ *
    (ospForm R m n * Matrix.fromBlocks A B C D) a b = 0) ↔ _
  rw [h1, h2]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext a b
      have h3 := h (Sum.inl a) (Sum.inl b)
      simp [blockParity] at h3
      rw [Matrix.neg_apply, Matrix.transpose_apply]
      exact eq_neg_of_add_eq_zero_left h3
    · ext a b
      have h3 := h (Sum.inl a) (Sum.inr b)
      simp only [blockParity, Sum.elim_inl, Sum.elim_inr, ZMod.val_zero, mul_zero, pow_zero,
        one_mul, Matrix.fromBlocks_apply₁₂] at h3
      rw [Matrix.neg_apply]
      exact eq_neg_of_add_eq_zero_right h3
    · have hD : Dᵀ * Matrix.J (Fin n) R = -(Matrix.J (Fin n) R * D) := by
        ext a b
        have h3 := h (Sum.inr a) (Sum.inr b)
        simp only [blockParity, Sum.elim_inr, h11, ZMod.val_zero, zero_mul, pow_zero, one_mul,
          Matrix.fromBlocks_apply₂₂] at h3
        rw [Matrix.neg_apply]
        exact eq_neg_of_add_eq_zero_left h3
      rw [Matrix.transpose_mul, hJ, Matrix.mul_neg, hD, neg_neg]
  · rintro ⟨hA, hB, hD⟩ (a | a) (b | b)
    · simp [blockParity, hA]
    · simp [blockParity, hB]
    · simp [blockParity, ZMod.val_one, hB, Matrix.transpose_mul, hJ]
    · have hD' : Dᵀ * Matrix.J (Fin n) R = -(Matrix.J (Fin n) R * D) := by
        rw [← hD, Matrix.transpose_mul, hJ, Matrix.mul_neg, neg_neg]
      simp [blockParity, h11, hD']

/-- A matrix of `osp(m|2n)` is given by its skew-symmetric even block `A`, the symmetric matrix
`J D` made from its odd block `D`, and its lower left block `C`. -/
noncomputable def ospEquiv (F : Type*) [Field F] (m n : ℕ) :
    ospSubmodule F m n ≃ₗ[F]
      (LieAlgebra.Orthogonal.so (Fin m) F × LinearMap.ker (skewPart F (Fin n ⊕ Fin n))) ×
        Matrix (Fin n ⊕ Fin n) (Fin m) F where
  toFun X :=
    have hX := (fromBlocks_mem_ospSubmodule_iff m n X.1.toBlocks₁₁ X.1.toBlocks₁₂ X.1.toBlocks₂₁
      X.1.toBlocks₂₂).1 (by rw [Matrix.fromBlocks_toBlocks]; exact X.2)
    ((⟨X.1.toBlocks₁₁, (LieAlgebra.Orthogonal.mem_so _ _ _).2 hX.1⟩,
      ⟨Matrix.J (Fin n) F * X.1.toBlocks₂₂, (mem_ker_skewPart _).2 hX.2.2⟩), X.1.toBlocks₂₁)
  map_add' X Y := by
    refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) ?_
    · rfl
    · change Matrix.J (Fin n) F * (X.1 + Y.1).toBlocks₂₂ =
        Matrix.J (Fin n) F * X.1.toBlocks₂₂ + Matrix.J (Fin n) F * Y.1.toBlocks₂₂
      rw [← Matrix.mul_add]
      rfl
    · rfl
  map_smul' c X := by
    refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) ?_
    · rfl
    · change Matrix.J (Fin n) F * (c • X.1).toBlocks₂₂ = c • (Matrix.J (Fin n) F * X.1.toBlocks₂₂)
      rw [← Matrix.mul_smul]
      rfl
    · rfl
  invFun Y := ⟨Matrix.fromBlocks Y.1.1.1 (-(Y.2ᵀ * Matrix.J (Fin n) F)) Y.2
      (-(Matrix.J (Fin n) F * Y.1.2.1)), by
    rw [fromBlocks_mem_ospSubmodule_iff]
    refine ⟨(LieAlgebra.Orthogonal.mem_so _ _ _).1 Y.1.1.2, rfl, ?_⟩
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.J_squared, neg_mul, one_mul, neg_neg]
    exact (mem_ker_skewPart _).1 Y.1.2.2⟩
  left_inv X := by
    have hX := (fromBlocks_mem_ospSubmodule_iff m n X.1.toBlocks₁₁ X.1.toBlocks₁₂ X.1.toBlocks₂₁
      X.1.toBlocks₂₂).1 (by rw [Matrix.fromBlocks_toBlocks]; exact X.2)
    refine Subtype.ext ?_
    change Matrix.fromBlocks X.1.toBlocks₁₁ (-(X.1.toBlocks₂₁ᵀ * Matrix.J (Fin n) F))
      X.1.toBlocks₂₁ (-(Matrix.J (Fin n) F * (Matrix.J (Fin n) F * X.1.toBlocks₂₂))) = X.1
    rw [← hX.2.1, ← Matrix.mul_assoc, Matrix.J_squared, neg_mul, one_mul, neg_neg,
      Matrix.fromBlocks_toBlocks]
  right_inv Y := by
    refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) ?_
    · exact Matrix.toBlocks_fromBlocks₁₁ _ _ _ _
    · change Matrix.J (Fin n) F * (Matrix.fromBlocks Y.1.1.1 (-(Y.2ᵀ * Matrix.J (Fin n) F)) Y.2
        (-(Matrix.J (Fin n) F * Y.1.2.1))).toBlocks₂₂ = Y.1.2.1
      rw [Matrix.toBlocks_fromBlocks₂₂, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.J_squared,
        neg_mul, one_mul, neg_neg]
    · exact Matrix.toBlocks_fromBlocks₂₁ _ _ _ _

/-- The dimension of `osp(m|2n)` is `m (m - 1) / 2 + n (2n + 1) + 2 m n`: the dimensions of
`so(m)`, of `sp(2n)` and of the odd part. -/
theorem finrank_ospSubmodule (F : Type*) [Field F] [CharZero F] (m n : ℕ) :
    Module.finrank F (ospSubmodule F m n) = m * (m - 1) / 2 + n * (2 * n + 1) + 2 * m * n := by
  rw [(ospEquiv F m n).finrank_eq, Module.finrank_prod, Module.finrank_prod, finrank_so_fin,
    Module.finrank_matrix, Module.finrank_self]
  have h := finrank_ker_skewPart_add F (Fin n ⊕ Fin n)
  simp only [Fintype.card_sum, Fintype.card_fin] at h ⊢
  have h2 : (n + n) * (n + n - 1) / 2 = n * (2 * n - 1) := by
    have : (n + n) * (n + n - 1) = 2 * (n * (2 * n - 1)) := by
      rw [← two_mul, mul_assoc]
    rw [this, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rw [h2] at h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at h ⊢
    exact h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h3 : (k + 1) * (2 * (k + 1) - 1) = 2 * k * k + 3 * k + 1 := by
      have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [this]
      ring
    rw [h3] at h
    have h4 : (k + 1 + (k + 1)) * (k + 1 + (k + 1)) = 4 * k * k + 8 * k + 4 := by ring
    have h5 : (k + 1) * (2 * (k + 1) + 1) = 2 * k * k + 5 * k + 3 := by ring
    have h6 : (k + 1 + (k + 1)) * m * 1 = 2 * m * (k + 1) := by ring
    rw [h4] at h
    rw [h5, h6]
    linarith

end LieSuperalgebraB
