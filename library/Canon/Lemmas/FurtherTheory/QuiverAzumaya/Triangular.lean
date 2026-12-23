/-
Factorisations of matrices over a non-commutative ring into triangular ones.
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Products of an upper and a lower triangular matrix over a non-commutative ring

A matrix over a non-commutative ring is a product `U L` of an invertible upper triangular matrix
and a lower triangular one with ones on the diagonal if and only if its lower right corner blocks
are invertible.  If such a matrix intertwines a lower triangular matrix with an upper triangular
one, then its two factors make both diagonal.
-/

namespace FurtherTheory.QuiverAzumaya

open Matrix

variable {B : Type*} [Ring B]

section Triangular

variable {n : ℕ} {M N : Matrix (Fin n) (Fin n) B}

/-- The diagonal of a product of lower triangular matrices. -/
theorem mul_apply_self_of_lower (hM : M.BlockTriangular OrderDual.toDual)
    (hN : N.BlockTriangular OrderDual.toDual) (i : Fin n) : (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
  rcases lt_or_gt_of_ne hj with h | h
  · rw [hN h, mul_zero]
  · rw [hM h, zero_mul]

/-- The diagonal of a product of upper triangular matrices. -/
theorem mul_apply_self_of_upper (hM : M.BlockTriangular id) (hN : N.BlockTriangular id)
    (i : Fin n) : (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
  rcases lt_or_gt_of_ne hj with h | h
  · rw [hM h, zero_mul]
  · rw [hN h, mul_zero]

/-- A matrix that is upper and lower triangular is diagonal. -/
theorem eq_diagonal_of_upper_lower (h : M.BlockTriangular id)
    (h' : M.BlockTriangular OrderDual.toDual) : M = Matrix.diagonal fun i => M i i := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Matrix.diagonal_apply_ne _ hij.ne, h' hij]
  · rw [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hij.ne', h hij]

end Triangular

/-- The factorisation `φ = U L` with an upper triangular matrix `U` and a lower triangular matrix
`L` with ones on the diagonal, with triangular inverses `U'` and `L'`. -/
structure IsUpperLower {n : ℕ} (φ U U' L L' : Matrix (Fin n) (Fin n) B) : Prop where
  eq_mul : φ = U * L
  upper : U.BlockTriangular id
  upper' : U'.BlockTriangular id
  lower : L.BlockTriangular OrderDual.toDual
  lower' : L'.BlockTriangular OrderDual.toDual
  apply_self : ∀ i, L i i = 1
  mul_upper' : U * U' = 1
  upper'_mul : U' * U = 1
  mul_lower' : L * L' = 1
  lower'_mul : L' * L = 1

namespace IsUpperLower

variable {n : ℕ} {φ U U' L L' X Y : Matrix (Fin n) (Fin n) B}

/-- The inverse of the lower triangular factor has ones on the diagonal. -/
theorem apply_self' (h : IsUpperLower φ U U' L L') (i : Fin n) : L' i i = 1 := by
  have e := congrFun (congrFun h.mul_lower' i) i
  rwa [mul_apply_self_of_lower h.lower h.lower', h.apply_self, one_mul, Matrix.one_apply_eq] at e

/-- If `φ X = Y φ` with `X` lower and `Y` upper triangular, then `L X L⁻¹` and `U⁻¹ Y U` are the
diagonal part of `X`. -/
theorem conj_eq_diagonal (h : IsUpperLower φ U U' L L') (hX : X.BlockTriangular OrderDual.toDual)
    (hY : Y.BlockTriangular id) (e : φ * X = Y * φ) :
    L * X * L' = Matrix.diagonal (fun i => X i i) ∧
      U' * Y * U = Matrix.diagonal fun i => X i i := by
  have key : L * X * L' = U' * Y * U := by
    have e' := congrArg (fun Z => U' * Z * L') e
    simp only [h.eq_mul, Matrix.mul_assoc] at e'
    rw [h.mul_lower', Matrix.mul_one, ← Matrix.mul_assoc U', h.upper'_mul, Matrix.one_mul] at e'
    simpa only [Matrix.mul_assoc] using e'
  have hd : L * X * L' = Matrix.diagonal fun i => X i i := by
    refine (eq_diagonal_of_upper_lower ?_ ((h.lower.mul hX).mul h.lower')).trans ?_
    · rw [key]
      exact (h.upper'.mul hY).mul h.upper
    · congr 1
      ext i
      rw [mul_apply_self_of_lower (h.lower.mul hX) h.lower', mul_apply_self_of_lower h.lower hX,
        h.apply_self, h.apply_self', one_mul, mul_one]
  exact ⟨hd, key ▸ hd⟩

/-- An element that commutes with the entries of `φ` commutes with those of its factors. -/
theorem commute (h : IsUpperLower φ U U' L L') {z : B} (hz : ∀ i j, Commute z (φ i j))
    (i j : Fin n) : Commute z (U i j) ∧ Commute z (L i j) ∧ Commute z (L' i j) := by
  have e : φ * Matrix.diagonal (fun _ => z) = Matrix.diagonal (fun _ => z) * φ := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, (hz i j).eq]
  obtain ⟨h₁, h₂⟩ := h.conj_eq_diagonal (Matrix.blockTriangular_diagonal _)
    (Matrix.blockTriangular_diagonal _) e
  simp only [Matrix.diagonal_apply_eq] at h₁ h₂
  have e₁ := congrArg (U * ·) h₂
  have e₂ := congrArg (· * L) h₁
  have e₃ := congrArg (L' * ·) h₁
  simp only [← Matrix.mul_assoc, h.mul_upper', h.lower'_mul, Matrix.one_mul] at e₁ e₃
  simp only [Matrix.mul_assoc, h.lower'_mul, Matrix.mul_one] at e₂
  have f₁ := congrFun (congrFun e₁ i) j
  have f₂ := congrFun (congrFun e₂ i) j
  have f₃ := congrFun (congrFun e₃ i) j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at f₁ f₂ f₃
  exact ⟨f₁, f₂.symm, f₃⟩

end IsUpperLower

/-- All lower right corner blocks of a matrix are invertible. -/
def HasCorners : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) B → Prop
  | 0, _ => True
  | _ + 1, φ => IsUnit φ ∧ HasCorners (φ.submatrix Fin.succ Fin.succ)

/-- A matrix made of a corner entry, a row, a column and a block. -/
def cornerBlock {n : ℕ} (a : B) (b c : Fin n → B) (D : Matrix (Fin n) (Fin n) B) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) B :=
  Matrix.of (Fin.cons (Fin.cons a b) fun i => Fin.cons (c i) (D i))

/-- The product of two such matrices. -/
theorem cornerBlock_mul {n : ℕ} (a a' : B) (b b' c c' : Fin n → B)
    (D D' : Matrix (Fin n) (Fin n) B) :
    cornerBlock a b c D * cornerBlock a' b' c' D' =
      cornerBlock (a * a' + b ⬝ᵥ c') (fun j => a * b' j + (b ᵥ* D') j)
        (fun i => c i * a' + (D *ᵥ c') i) (Matrix.of fun i j => c i * b' j + (D * D') i j) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [cornerBlock, Matrix.mul_apply, Fin.sum_univ_succ, dotProduct, Matrix.vecMul,
      Matrix.mulVec]

omit [Ring B] in
/-- Every matrix is of this form. -/
theorem eq_cornerBlock {n : ℕ} (φ : Matrix (Fin (n + 1)) (Fin (n + 1)) B) :
    φ = cornerBlock (φ 0 0) (fun j => φ 0 j.succ) (fun i => φ i.succ 0)
      (φ.submatrix Fin.succ Fin.succ) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [cornerBlock]

/-- The identity is of this form. -/
theorem cornerBlock_one {n : ℕ} : cornerBlock (1 : B) 0 0 (1 : Matrix (Fin n) (Fin n) B) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [cornerBlock, Matrix.one_apply, (Fin.succ_ne_zero _).symm]

/-- Such a matrix is upper triangular if the column vanishes and the block is. -/
theorem cornerBlock_upper {n : ℕ} (a : B) (b : Fin n → B) {D : Matrix (Fin n) (Fin n) B}
    (hD : D.BlockTriangular id) : (cornerBlock a b 0 D).BlockTriangular id := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [cornerBlock]
  exact fun h => hD h

/-- Such a matrix is lower triangular if the row vanishes and the block is. -/
theorem cornerBlock_lower {n : ℕ} (a : B) (c : Fin n → B) {D : Matrix (Fin n) (Fin n) B}
    (hD : D.BlockTriangular OrderDual.toDual) :
    (cornerBlock a 0 c D).BlockTriangular OrderDual.toDual := by
  intro i j h
  rw [OrderDual.toDual_lt_toDual] at h
  induction j using Fin.cases with
  | zero => simp at h
  | succ j =>
    induction i using Fin.cases with
    | zero => simp [cornerBlock]
    | succ i => exact hD (Fin.succ_lt_succ_iff.1 h)

/-- **A matrix with invertible corner blocks has a factorisation.** -/
theorem HasCorners.exists_isUpperLower {n : ℕ} {φ : Matrix (Fin n) (Fin n) B}
    (h : HasCorners φ) : ∃ U U' L L', IsUpperLower φ U U' L L' := by
  induction n with
  | zero =>
    exact ⟨φ, φ, φ, φ, Subsingleton.elim _ _, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, Subsingleton.elim _ _,
      Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨⟨u, hu⟩, hs⟩ := h
    obtain ⟨U, U', L, L', hUL⟩ := ih hs
    set ψ := φ.submatrix Fin.succ Fin.succ with hψ
    let ψ' := L' * U'
    have h₁ : ψ * ψ' = 1 := by
      rw [hUL.eq_mul, Matrix.mul_assoc, ← Matrix.mul_assoc L, hUL.mul_lower', Matrix.one_mul,
        hUL.mul_upper']
    have h₂ : ψ' * ψ = 1 := by
      rw [hUL.eq_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U', hUL.upper'_mul, Matrix.one_mul,
        hUL.lower'_mul]
    set a := φ 0 0
    set b : Fin n → B := fun j => φ 0 j.succ
    set c : Fin n → B := fun i => φ i.succ 0
    have hφ : φ = cornerBlock a b c ψ := eq_cornerBlock φ
    set t := (u⁻¹).val 0 0
    set b' : Fin n → B := fun j => (u⁻¹).val 0 j.succ
    set c' : Fin n → B := fun i => (u⁻¹).val i.succ 0
    have hu' : (u⁻¹).val = cornerBlock t b' c' ((u⁻¹).val.submatrix Fin.succ Fin.succ) :=
      eq_cornerBlock _
    have e₁ := u.mul_inv
    have e₂ := u.inv_mul
    rw [hu, hφ, hu', cornerBlock_mul] at e₁ e₂
    have e₁₀ : a * t + b ⬝ᵥ c' = 1 := congrFun (congrFun e₁ 0) 0
    have e₂₀ : t * a + b' ⬝ᵥ c = 1 := congrFun (congrFun e₂ 0) 0
    have e₁c : ψ *ᵥ c' = fun i => -(c i * t) := funext fun i => by
      have : c i * t + (ψ *ᵥ c') i = 0 := congrFun (congrFun e₁ i.succ) 0
      rw [eq_neg_iff_add_eq_zero, add_comm, this]
    have e₂b : b' ᵥ* ψ = fun j => -(t * b j) := funext fun j => by
      have : t * b j + (b' ᵥ* ψ) j = 0 := congrFun (congrFun e₂ 0) j.succ
      rw [eq_neg_iff_add_eq_zero, add_comm, this]
    set s := a - b ⬝ᵥ (ψ' *ᵥ c) with hs'
    have hst : s * t = 1 := by
      have : c' = fun i => -((ψ' *ᵥ c) i * t) := by
        rw [← Matrix.one_mulVec c', ← h₂, ← Matrix.mulVec_mulVec, e₁c]
        ext i
        simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
      rw [← e₁₀, this, hs', sub_mul, sub_eq_add_neg]
      simp [dotProduct, Finset.sum_mul, mul_assoc]
    have hts : t * s = 1 := by
      have : b' = fun j => -(t * (b ᵥ* ψ') j) := by
        rw [← Matrix.vecMul_one b', ← h₁, ← Matrix.vecMul_vecMul, e₂b]
        ext i
        simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]
      rw [← e₂₀, this, hs', mul_sub, sub_eq_add_neg, Matrix.dotProduct_mulVec]
      simp [dotProduct, Finset.mul_sum, mul_assoc]
    refine ⟨cornerBlock s (b ᵥ* L') 0 U, cornerBlock t (fun j => -(t * (b ᵥ* ψ') j)) 0 U',
      cornerBlock 1 0 (U' *ᵥ c) L, cornerBlock 1 0 (-(ψ' *ᵥ c)) L', ?_,
      cornerBlock_upper _ _ hUL.upper, cornerBlock_upper _ _ hUL.upper',
      cornerBlock_lower _ _ hUL.lower, cornerBlock_lower _ _ hUL.lower', fun i => ?_, ?_, ?_, ?_,
      ?_⟩
    · rw [hφ, cornerBlock_mul]
      congr 1
      · rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, mul_one, hs', sub_add_cancel]
      · ext j
        simp [Matrix.vecMul_vecMul, hUL.lower'_mul]
      · ext i
        simp [Matrix.mulVec_mulVec, hUL.mul_upper']
      · ext i j
        simp [hUL.eq_mul]
    · exact Fin.cases rfl (fun i => hUL.apply_self i) i
    · rw [cornerBlock_mul, ← cornerBlock_one]
      congr 1
      · simp [hst]
      · ext j
        simp [Matrix.vecMul_vecMul, ← mul_assoc, hst, ψ']
      · ext i
        simp
      · ext i j
        simp [hUL.mul_upper']
    · rw [cornerBlock_mul, ← cornerBlock_one]
      congr 1
      · simp [hts]
      · have : (fun j => -(t * (b ᵥ* ψ') j)) ᵥ* U = fun j => -(t * (b ᵥ* L') j) := by
          have e : b ᵥ* L' = b ᵥ* ψ' ᵥ* U := by
            rw [Matrix.vecMul_vecMul, Matrix.mul_assoc, hUL.upper'_mul, Matrix.mul_one]
          show (-(t • (b ᵥ* ψ'))) ᵥ* U = _
          rw [Matrix.neg_vecMul, Matrix.smul_vecMul, ← e]
          rfl
        ext j
        simp [this]
      · ext i
        simp
      · ext i j
        simp [hUL.upper'_mul]
    · rw [cornerBlock_mul, ← cornerBlock_one]
      congr 1
      · simp
      · ext j
        simp
      · ext i
        simp [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ψ', hUL.mul_lower']
      · ext i j
        simp [hUL.mul_lower']
    · rw [cornerBlock_mul, ← cornerBlock_one]
      congr 1
      · simp
      · ext j
        simp
      · ext i
        simp [Matrix.mulVec_mulVec, ψ']
      · ext i j
        simp [hUL.lower'_mul]

/-- Homomorphisms keep invertible corner blocks. -/
theorem HasCorners.map {C : Type*} [Ring C] (f : B →+* C) {n : ℕ} {φ : Matrix (Fin n) (Fin n) B}
    (h : HasCorners φ) : HasCorners (φ.map f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨h.1.map f.mapMatrix, ih h.2⟩

/-- The corner blocks of the identity are invertible. -/
theorem hasCorners_one {n : ℕ} : HasCorners (1 : Matrix (Fin n) (Fin n) B) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨isUnit_one, by rwa [Matrix.submatrix_one _ (Fin.succ_injective n)]⟩

/-- The block of a product with an upper triangular matrix on the left. -/
theorem submatrix_mul_of_upper {n : ℕ} {P M : Matrix (Fin (n + 1)) (Fin (n + 1)) B}
    (hP : P.BlockTriangular id) : (P * M).submatrix Fin.succ Fin.succ =
      P.submatrix Fin.succ Fin.succ * M.submatrix Fin.succ Fin.succ := by
  ext i j
  have h0 : P i.succ 0 = 0 := hP (Fin.succ_pos i)
  simp [Matrix.mul_apply, Fin.sum_univ_succ, h0]

/-- The block of a product with a lower triangular matrix on the right. -/
theorem submatrix_mul_of_lower {n : ℕ} {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) B}
    (hN : N.BlockTriangular OrderDual.toDual) : (M * N).submatrix Fin.succ Fin.succ =
      M.submatrix Fin.succ Fin.succ * N.submatrix Fin.succ Fin.succ := by
  ext i j
  have h0 : N 0 j.succ = 0 := hN (OrderDual.toDual_lt_toDual.2 (Fin.succ_pos j))
  simp [Matrix.mul_apply, Fin.sum_univ_succ, h0]

/-- Invertible upper triangular matrices on the left and lower triangular ones on the right keep
invertible corner blocks. -/
theorem HasCorners.mul_mul {n : ℕ} {φ P P' N N' : Matrix (Fin n) (Fin n) B} (h : HasCorners φ)
    (hP : P.BlockTriangular id) (hP' : P'.BlockTriangular id) (h₁ : P * P' = 1) (h₂ : P' * P = 1)
    (hN : N.BlockTriangular OrderDual.toDual) (hN' : N'.BlockTriangular OrderDual.toDual)
    (h₃ : N * N' = 1) (h₄ : N' * N = 1) : HasCorners (P * φ * N) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨(Units.isUnit ⟨P, P', h₁, h₂⟩ |>.mul h.1).mul (Units.isUnit ⟨N, N', h₃, h₄⟩), ?_⟩
    rw [submatrix_mul_of_lower hN, submatrix_mul_of_upper hP]
    have one : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) B).submatrix Fin.succ Fin.succ = 1 :=
      Matrix.submatrix_one _ (Fin.succ_injective n)
    exact ih (P' := P'.submatrix Fin.succ Fin.succ) (N' := N'.submatrix Fin.succ Fin.succ) h.2
      (fun i j hij => hP (Fin.succ_lt_succ_iff.2 hij))
      (fun i j hij => hP' (Fin.succ_lt_succ_iff.2 hij))
      (by rw [← submatrix_mul_of_upper hP, h₁, one])
      (by rw [← submatrix_mul_of_upper hP', h₂, one])
      (fun i j hij => hN (Fin.succ_lt_succ_iff.2 hij))
      (fun i j hij => hN' (Fin.succ_lt_succ_iff.2 hij))
      (by rw [← submatrix_mul_of_lower hN', h₃, one])
      (by rw [← submatrix_mul_of_lower hN, h₄, one])

/-- A matrix with a factorisation has invertible corner blocks. -/
theorem IsUpperLower.hasCorners {n : ℕ} {φ U U' L L' : Matrix (Fin n) (Fin n) B}
    (h : IsUpperLower φ U U' L L') : HasCorners φ := by
  rw [h.eq_mul, ← Matrix.mul_one U]
  exact hasCorners_one.mul_mul h.upper h.upper' h.mul_upper' h.upper'_mul h.lower h.lower'
    h.mul_lower' h.lower'_mul

end FurtherTheory.QuiverAzumaya
