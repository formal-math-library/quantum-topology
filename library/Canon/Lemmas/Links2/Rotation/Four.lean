/-
Rotations of the quaternions.
-/
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Rotations of the quaternions

A rotation of the space of quaternions, in the basis `1`, `i`, `j`, `k`, is the product of a
rotation of the imaginary quaternions and the multiplication by a unit quaternion on the right.

## Main definitions

* `Published2.Rotation.mulRightMatrix x`: the matrix of `q ↦ q x`.
* `Published2.Rotation.extend g`: the matrix that fixes `1` and is `g` on the imaginary quaternions.
-/

open scoped Quaternion
open Matrix

namespace Published2.Rotation

/-- The matrix of `q ↦ q x` in the basis `1`, `i`, `j`, `k` of the quaternions. -/
def mulRightMatrix (x : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![x.re, -x.imI, -x.imJ, -x.imK;
    x.imI, x.re, x.imK, -x.imJ;
    x.imJ, -x.imK, x.re, x.imI;
    x.imK, x.imJ, -x.imI, x.re]

/-- The matrix that fixes the first vector of the basis and acts as `g` on the others. -/
def extend (g : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  reindex (finSumFinEquiv (m := 1)) (finSumFinEquiv (m := 1)) (fromBlocks 1 0 0 g)

/-- The quaternion in the first column of a matrix. -/
def firstColumn (A : Matrix (Fin 4) (Fin 4) ℝ) : ℍ[ℝ] :=
  ⟨A 0 0, A 1 0, A 2 0, A 3 0⟩

theorem transpose_mulRightMatrix_mul (x : ℍ[ℝ]) :
    (mulRightMatrix x)ᵀ * mulRightMatrix x = Quaternion.normSq x • (1 : Matrix _ _ ℝ) := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [mulRightMatrix, Matrix.mul_apply, Fin.sum_univ_four, Quaternion.normSq_def'] <;> ring

theorem det_mulRightMatrix (x : ℍ[ℝ]) : (mulRightMatrix x).det = Quaternion.normSq x ^ 2 := by
  simp [Matrix.det_succ_row_zero, mulRightMatrix, Fin.sum_univ_succ, Quaternion.normSq_def',
    Fin.succAbove]
  ring

theorem mulRightMatrix_mem {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    mulRightMatrix x ∈ specialOrthogonalGroup (Fin 4) ℝ := by
  have h : Quaternion.normSq x = 1 := by rw [Quaternion.normSq_eq_norm_mul_self, hx, one_mul]
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  refine ⟨?_, by rw [det_mulRightMatrix, h, one_pow]⟩
  have := transpose_mulRightMatrix_mul x
  rw [h, one_smul] at this
  exact this

theorem det_extend (g : Matrix (Fin 3) (Fin 3) ℝ) : (extend g).det = g.det := by
  rw [extend, det_reindex_self, det_fromBlocks_zero₂₁, det_one, one_mul]

theorem extend_transpose_mul (g : Matrix (Fin 3) (Fin 3) ℝ) :
    (extend g)ᵀ * extend g = extend (gᵀ * g) := by
  simp only [extend, reindex_apply, transpose_submatrix, fromBlocks_transpose, submatrix_mul_equiv,
    fromBlocks_multiply]
  simp

theorem extend_one : extend 1 = 1 := by
  rw [extend, fromBlocks_one, reindex_apply, submatrix_one_equiv]

theorem extend_injective : Function.Injective extend := fun _ _ e =>
  (fromBlocks_inj.1 ((reindex _ _).injective e)).2.2.2

theorem extend_mem_iff {g : Matrix (Fin 3) (Fin 3) ℝ} :
    extend g ∈ specialOrthogonalGroup (Fin 4) ℝ ↔ g ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_specialOrthogonalGroup_iff, det_extend,
    mem_orthogonalGroup_iff', mem_orthogonalGroup_iff']
  refine and_congr_left fun _ => ?_
  rw [extend_transpose_mul, ← extend_one, extend_injective.eq_iff]

/-- A rotation that fixes the first vector of the basis is an extension. -/
theorem extend_submatrix {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ specialOrthogonalGroup (Fin 4) ℝ) (h : firstColumn A = 1) :
    extend (A.submatrix Fin.succ Fin.succ) = A := by
  have h0 : A 0 0 = 1 := congrArg QuaternionAlgebra.re h
  have h1 : A 1 0 = 0 := congrArg QuaternionAlgebra.imI h
  have h2 : A 2 0 = 0 := congrArg QuaternionAlgebra.imJ h
  have h3 : A 3 0 = 0 := congrArg QuaternionAlgebra.imK h
  have hr := congrFun (congrFun ((mem_orthogonalGroup_iff _ _).1 hA.1) 0) 0
  simp only [mul_apply, transpose_apply, Fin.sum_univ_four, one_apply_eq, h0] at hr
  have h4 := mul_self_nonneg (A 0 1)
  have h5 := mul_self_nonneg (A 0 2)
  have h6 := mul_self_nonneg (A 0 3)
  have h7 : A 0 1 = 0 := mul_self_eq_zero.1 (by linarith)
  have h8 : A 0 2 = 0 := mul_self_eq_zero.1 (by linarith)
  have h9 : A 0 3 = 0 := mul_self_eq_zero.1 (by linarith)
  ext r c
  fin_cases r <;> fin_cases c <;> first | rfl | exact Eq.symm ‹_›

theorem firstColumn_mul_extend (x : ℍ[ℝ]) (g : Matrix (Fin 3) (Fin 3) ℝ) :
    firstColumn (mulRightMatrix x * extend g) = x := by
  have h (r : Fin 4) : (mulRightMatrix x * extend g) r 0 = mulRightMatrix x r 0 := by
    have e : extend g 0 0 = 1 ∧ extend g 1 0 = 0 ∧ extend g 2 0 = 0 ∧ extend g 3 0 = 0 :=
      ⟨rfl, rfl, rfl, rfl⟩
    simp [mul_apply, Fin.sum_univ_four, e]
  ext <;> exact h _

theorem norm_firstColumn {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ specialOrthogonalGroup (Fin 4) ℝ) : ‖firstColumn A‖ = 1 := by
  have h := congrFun (congrFun ((mem_orthogonalGroup_iff' _ _).1 hA.1) 0) 0
  simp only [mul_apply, transpose_apply, Fin.sum_univ_four, one_apply_eq] at h
  have h' : Quaternion.normSq (firstColumn A) = 1 := by
    refine (Quaternion.normSq_def' _).trans (Eq.trans ?_ h)
    simp only [firstColumn]
    ring
  rw [Quaternion.normSq_eq_norm_mul_self] at h'
  nlinarith [norm_nonneg (firstColumn A)]

/-- A rotation, followed by the multiplication with the conjugate of its first column. -/
def straighten (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (mulRightMatrix (firstColumn A))ᵀ * A

theorem mulRightMatrix_mul_transpose {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    mulRightMatrix x * (mulRightMatrix x)ᵀ = 1 :=
  (mem_orthogonalGroup_iff _ _).1 (mulRightMatrix_mem hx).1

theorem transpose_mul_mulRightMatrix {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    (mulRightMatrix x)ᵀ * mulRightMatrix x = 1 :=
  (mem_orthogonalGroup_iff' _ _).1 (mulRightMatrix_mem hx).1

theorem transpose_mem {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A ∈ specialOrthogonalGroup (Fin 4) ℝ) :
    Aᵀ ∈ specialOrthogonalGroup (Fin 4) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff', transpose_transpose, det_transpose]
  exact ⟨(mem_orthogonalGroup_iff _ _).1 hA.1, (mem_specialOrthogonalGroup_iff.1 hA).2⟩

theorem straighten_mem {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A ∈ specialOrthogonalGroup (Fin 4) ℝ) :
    straighten A ∈ specialOrthogonalGroup (Fin 4) ℝ :=
  mul_mem (transpose_mem (mulRightMatrix_mem (norm_firstColumn hA))) hA

theorem firstColumn_straighten {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ specialOrthogonalGroup (Fin 4) ℝ) : firstColumn (straighten A) = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self (firstColumn A)
  rw [norm_firstColumn hA, one_mul, Quaternion.normSq_def'] at h
  simp only [firstColumn] at h
  ext <;> simp [straighten, firstColumn, mulRightMatrix, mul_apply, Fin.sum_univ_four] <;> linarith

theorem straighten_mul_extend {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (g : Matrix (Fin 3) (Fin 3) ℝ) :
    straighten (mulRightMatrix x * extend g) = extend g := by
  rw [straighten, firstColumn_mul_extend, ← mul_assoc, transpose_mul_mulRightMatrix hx, one_mul]

theorem mul_straighten {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A ∈ specialOrthogonalGroup (Fin 4) ℝ) :
    mulRightMatrix (firstColumn A) * straighten A = A := by
  rw [straighten, ← mul_assoc, mulRightMatrix_mul_transpose (norm_firstColumn hA), one_mul]

theorem submatrix_extend (g : Matrix (Fin 3) (Fin 3) ℝ) :
    (extend g).submatrix Fin.succ Fin.succ = g := by
  ext r c
  fin_cases r <;> fin_cases c <;> rfl

/-- The first matrix is that of the multiplication on the right. -/
theorem equivTuple_mulRightMatrix_mulVec (x : ℍ[ℝ]) (v : Fin 4 → ℝ) :
    (Quaternion.equivTuple ℝ).symm (mulRightMatrix x *ᵥ v) =
      (Quaternion.equivTuple ℝ).symm v * x := by
  obtain ⟨q, rfl⟩ := (Quaternion.equivTuple ℝ).surjective v
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_apply,
    Quaternion.equivTuple_apply, Quaternion.equivTuple_apply]
  ext r
  fin_cases r <;> simp [mulRightMatrix, mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- The second matrix fixes the real part. -/
theorem extend_mulVec (g : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (v : Fin 3 → ℝ) :
    extend g *ᵥ Fin.cons t v = Fin.cons t (g *ᵥ v) := by
  ext r
  have e (c) : extend g 0 (Fin.succ c) = 0 := by fin_cases c <;> rfl
  have e' (r) : extend g (Fin.succ r) 0 = 0 := by fin_cases r <;> rfl
  have e'' : extend g 0 0 = 1 := rfl
  have h (r c) : extend g (Fin.succ r) (Fin.succ c) = g r c :=
    congrFun (congrFun (submatrix_extend g) r) c
  refine Fin.cases ?_ (fun r => ?_) r
  · simp [mulVec, dotProduct, Fin.sum_univ_succ (n := 3), e, e'']
  · simp [mulVec, dotProduct, Fin.sum_univ_succ (n := 3), e', h]

theorem continuous_mulRightMatrix : Continuous mulRightMatrix := by
  refine continuous_matrix fun r c => ?_
  fin_cases r <;> fin_cases c <;> simp only [mulRightMatrix] <;>
    first
    | exact Quaternion.continuous_re | exact Quaternion.continuous_imI
    | exact Quaternion.continuous_imJ | exact Quaternion.continuous_imK
    | exact Quaternion.continuous_imI.neg | exact Quaternion.continuous_imJ.neg
    | exact Quaternion.continuous_imK.neg

theorem continuous_extend : Continuous extend :=
  (continuous_const.matrix_fromBlocks continuous_const continuous_const
    continuous_id).matrix_reindex _ _

theorem continuous_firstColumn : Continuous firstColumn := by
  have h : firstColumn = fun A => Quaternion.linearIsometryEquivTuple.symm
      (WithLp.toLp 2 fun r : Fin 4 => A r 0) := rfl
  rw [h]
  fun_prop

end Published2.Rotation
