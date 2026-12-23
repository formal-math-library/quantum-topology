/-
Complex gamma matrices in even dimension.
-/
import Canon.Lemmas.SymmetryType.SpinCover.GammaMatrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Complex gamma matrices

The Clifford relations of `ℝ^(2m)` have a representation by Hermitian matrices of size `2^m`
which are odd for a grading of the standard basis: two new coordinates `a`, `b` act in size
`2^(m+1)` by exchanging two copies of size `2^m` through the grading, with the factors `a ± i b`.
The real gamma matrices (`Matrix.gammaMatrix`) have size `2^(2m)`; these are the irreducible
ones.

## Main definitions and results

* `Matrix.complexGamma m`: Clifford multiplication by vectors of `ℝ^(2m)`.
* `Matrix.spinorParity m`: the even vectors of the standard basis.
* `Matrix.complexGamma_mul_self`, `Matrix.conjTranspose_complexGamma`,
  `Matrix.complexGamma_odd`.
-/

noncomputable section

namespace Matrix

variable {m : ℕ}

/-- A block matrix of size `2 ^ (m + 1)` from four complex blocks of size `2 ^ m`. -/
def spinorBlock (a b c d : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ :=
  (fromBlocks a b c d).submatrix (doublingEquiv m).symm (doublingEquiv m).symm

/-- Complex block matrices multiply blockwise. -/
theorem spinorBlock_mul (a b c d a' b' c' d' : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    spinorBlock a b c d * spinorBlock a' b' c' d' =
      spinorBlock (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  rw [spinorBlock, spinorBlock, submatrix_mul_equiv, fromBlocks_multiply, spinorBlock]

/-- Complex block matrices add blockwise. -/
theorem spinorBlock_add (a b c d a' b' c' d' : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    spinorBlock a b c d + spinorBlock a' b' c' d' =
      spinorBlock (a + a') (b + b') (c + c') (d + d') := by
  rw [spinorBlock, spinorBlock, spinorBlock, ← fromBlocks_add, submatrix_add]
  rfl

/-- Real scalars multiply blockwise. -/
theorem smul_spinorBlock (r : ℝ) (a b c d : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    r • spinorBlock a b c d = spinorBlock (r • a) (r • b) (r • c) (r • d) := by
  rw [spinorBlock, spinorBlock, ← fromBlocks_smul, submatrix_smul]
  rfl

/-- Complex block matrices are negated blockwise. -/
theorem neg_spinorBlock (a b c d : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    -spinorBlock a b c d = spinorBlock (-a) (-b) (-c) (-d) := by
  rw [spinorBlock, spinorBlock, ← fromBlocks_neg, submatrix_neg]
  rfl

/-- The adjoint of a block matrix. -/
theorem conjTranspose_spinorBlock (a b c d : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    (spinorBlock a b c d)ᴴ = spinorBlock aᴴ cᴴ bᴴ dᴴ := by
  rw [spinorBlock, spinorBlock, conjTranspose_submatrix, fromBlocks_conjTranspose]

/-- A scalar matrix is made of two scalar blocks. -/
theorem spinorBlock_smul_one (r : ℂ) :
    spinorBlock (r • (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) 0 0 (r • 1) =
      r • (1 : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ) := by
  have h : (fromBlocks (r • (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) 0 0 (r • 1)) =
      r • (1 : Matrix (Fin (2 ^ m) ⊕ Fin (2 ^ m)) (Fin (2 ^ m) ⊕ Fin (2 ^ m)) ℂ) := by
    rw [← fromBlocks_one, fromBlocks_smul, smul_zero]
  rw [spinorBlock, h, submatrix_smul, Pi.smul_apply, Pi.smul_apply, submatrix_one_equiv]

/-- The even vectors of the standard basis of the spinors. -/
def spinorParity : ∀ m : ℕ, Fin (2 ^ m) → Bool
  | 0, _ => true
  | m + 1, i => Sum.elim (spinorParity m) (fun j => !spinorParity m j) ((doublingEquiv m).symm i)

/-- The grading of the spinors. -/
def spinorGrading (m : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  diagonal fun i => if spinorParity m i then 1 else -1

/-- The grading in the next size. -/
theorem spinorGrading_succ (m : ℕ) :
    spinorGrading (m + 1) = spinorBlock (spinorGrading m) 0 0 (-spinorGrading m) := by
  rw [spinorBlock, spinorGrading, spinorGrading, diagonal_neg, fromBlocks_diagonal,
    submatrix_diagonal_equiv]
  congr 1
  funext i
  rcases h : (doublingEquiv m).symm i with j | j <;>
    cases hj : spinorParity m j <;> simp [spinorParity, h, hj]

/-- The grading squares to one. -/
theorem spinorGrading_mul_self (m : ℕ) : spinorGrading m * spinorGrading m = 1 := by
  rw [spinorGrading, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  split_ifs <;> simp

/-- The grading is self-adjoint. -/
theorem conjTranspose_spinorGrading (m : ℕ) : (spinorGrading m)ᴴ = spinorGrading m := by
  rw [spinorGrading, diagonal_conjTranspose]
  congr 1
  funext i
  simp only [Pi.star_apply]
  split_ifs <;> simp

/-- A matrix commutes with the grading exactly if it keeps the parity. -/
theorem commute_spinorGrading_iff {x : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} :
    Commute x (spinorGrading m) ↔ ∀ i j, spinorParity m i ≠ spinorParity m j → x i j = 0 := by
  constructor
  · intro h i j hij
    have h1 := congrFun (congrFun h.eq i) j
    rw [spinorGrading, mul_diagonal, diagonal_mul] at h1
    cases hi : spinorParity m i <;> cases hj : spinorParity m j <;> simp [hi, hj] at h1 hij ⊢
    · exact self_eq_neg.1 h1
    · exact neg_eq_self.1 h1
  · intro h
    refine Matrix.ext fun i j => ?_
    rw [spinorGrading, mul_diagonal, diagonal_mul]
    cases hi : spinorParity m i <;> cases hj : spinorParity m j <;>
      simp [h i j, hi, hj]

/-- A matrix anticommutes with the grading exactly if it changes the parity. -/
theorem spinorGrading_anticomm_iff {x : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} :
    spinorGrading m * x = -(x * spinorGrading m) ↔
      ∀ i j, spinorParity m i = spinorParity m j → x i j = 0 := by
  constructor
  · intro h i j hij
    have h1 := congrFun (congrFun h i) j
    rw [neg_apply, spinorGrading, mul_diagonal, diagonal_mul] at h1
    cases hi : spinorParity m i <;> cases hj : spinorParity m j <;> simp [hi, hj] at h1 hij ⊢
    · exact neg_eq_self.1 h1
    · exact self_eq_neg.1 h1
  · intro h
    refine Matrix.ext fun i j => ?_
    rw [neg_apply, spinorGrading, mul_diagonal, diagonal_mul]
    cases hi : spinorParity m i <;> cases hj : spinorParity m j <;>
      simp [h i j, hi, hj]

/-- Clifford multiplication by a vector of `ℝ^(2m)`. -/
def complexGamma : ∀ m : ℕ, (Fin (2 * m) → ℝ) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ
  | 0, _ => 0
  | m + 1, u =>
    let a : ℝ := u (Fin.last (2 * m + 1))
    let b : ℝ := u (Fin.last (2 * m)).castSucc
    let x := complexGamma m fun i => u i.castSucc.castSucc
    spinorBlock x (((a : ℂ) - b * Complex.I) • spinorGrading m)
      (((a : ℂ) + b * Complex.I) • spinorGrading m) x

/-- Clifford multiplication is odd. -/
theorem spinorGrading_mul_complexGamma : ∀ (m : ℕ) (u : Fin (2 * m) → ℝ),
    spinorGrading m * complexGamma m u = -(complexGamma m u * spinorGrading m)
  | 0, u => by simp [complexGamma]
  | m + 1, u => by
    have ih := spinorGrading_mul_complexGamma m fun i => u i.castSucc.castSucc
    simp only [complexGamma, spinorGrading_succ, spinorBlock_mul, neg_spinorBlock, zero_mul,
      mul_zero, add_zero, zero_add, neg_mul, mul_neg, neg_neg, ih, smul_mul_assoc, mul_smul_comm, smul_zero, smul_neg]

/-- Clifford multiplication is odd, entrywise. -/
theorem complexGamma_odd (u : Fin (2 * m) → ℝ) (i j : Fin (2 ^ m))
    (h : spinorParity m i = spinorParity m j) : complexGamma m u i j = 0 :=
  spinorGrading_anticomm_iff.1 (spinorGrading_mul_complexGamma m u) i j h

/-- Clifford multiplication is self-adjoint. -/
theorem conjTranspose_complexGamma : ∀ (m : ℕ) (u : Fin (2 * m) → ℝ),
    (complexGamma m u)ᴴ = complexGamma m u
  | 0, _ => conjTranspose_zero
  | m + 1, u => by
    simp [complexGamma, conjTranspose_spinorBlock, conjTranspose_complexGamma m,
      conjTranspose_spinorGrading, sub_eq_add_neg]

/-- The square of Clifford multiplication is the squared length. -/
theorem complexGamma_mul_self : ∀ (m : ℕ) (u : Fin (2 * m) → ℝ),
    complexGamma m u * complexGamma m u = ((u ⬝ᵥ u : ℝ) : ℂ) • 1
  | 0, u => by
    simp [complexGamma]
  | m + 1, u => by
    have ih := complexGamma_mul_self m fun i => u i.castSucc.castSucc
    have hc := spinorGrading_mul_complexGamma m fun i => u i.castSucc.castSucc
    have hd : u ⬝ᵥ u = (fun i : Fin (2 * m) => u i.castSucc.castSucc) ⬝ᵥ
        (fun i : Fin (2 * m) => u i.castSucc.castSucc) +
          u (Fin.last (2 * m)).castSucc * u (Fin.last (2 * m)).castSucc +
          u (Fin.last (2 * m + 1)) * u (Fin.last (2 * m + 1)) :=
      (Fin.sum_univ_castSucc (n := 2 * m + 1) fun i => u i * u i).trans
        (congrArg (· + _) (Fin.sum_univ_castSucc _))
    rw [complexGamma, spinorBlock_mul, ← spinorBlock_smul_one]
    simp only [ih, smul_mul_assoc, mul_smul_comm, spinorGrading_mul_self, hc, smul_neg,
      add_neg_cancel, neg_add_cancel, smul_smul, ← add_smul]
    congr 2 <;> (rw [hd]; push_cast; ring_nf; simp [Complex.I_sq])

/-- Clifford multiplication is additive. -/
theorem complexGamma_add : ∀ (m : ℕ) (u v : Fin (2 * m) → ℝ),
    complexGamma m (u + v) = complexGamma m u + complexGamma m v
  | 0, _, _ => (add_zero _).symm
  | m + 1, u, v => by
    have ih := complexGamma_add m (fun i => u i.castSucc.castSucc)
      fun i => v i.castSucc.castSucc
    simp only [complexGamma, spinorBlock_add, ← add_smul, Pi.add_apply]
    congr 1 <;> first | exact ih | (congr 1; push_cast; ring)

/-- Clifford multiplication commutes with real scalars. -/
theorem complexGamma_smul : ∀ (m : ℕ) (r : ℝ) (u : Fin (2 * m) → ℝ),
    complexGamma m (r • u) = r • complexGamma m u
  | 0, _, _ => (smul_zero _).symm
  | m + 1, r, u => by
    have ih := complexGamma_smul m r fun i => u i.castSucc.castSucc
    simp only [complexGamma, smul_spinorBlock, ← smul_assoc, Pi.smul_apply, smul_eq_mul]
    congr 1 <;> first | exact ih | (congr 1; rw [Complex.real_smul]; push_cast; ring)

/-- Clifford multiplication as a linear map. -/
def complexGammaₗ (m : ℕ) :
    (Fin (2 * m) → ℝ) →ₗ[ℝ] Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ where
  toFun := complexGamma m
  map_add' := complexGamma_add m
  map_smul' := complexGamma_smul m

end Matrix

end
