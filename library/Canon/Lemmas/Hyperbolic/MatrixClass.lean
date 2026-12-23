/-
The class in `PSL(2, ℂ)` of an invertible matrix.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# The class of an invertible matrix

Every invertible complex matrix is a multiple of a matrix of determinant one, which is unique up
to sign.  So it has a class in `PSL(2, ℂ)`, which depends continuously on it.

## Main results

* `Hyperbolic.matrixClass_eq_mk`: the class is that of any multiple of determinant one.
* `Hyperbolic.matrixClass_mul`: products go to products.
* `Hyperbolic.matrixClass_eq_one_iff`: the kernel.
* `Hyperbolic.continuous_matrixClass`: continuity.
-/

open Matrix
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic

/-- The class in `PSL(2, ℂ)` of a complex matrix; it is `1` for a matrix that is not
invertible. -/
def matrixClass (M : Matrix (Fin 2) (Fin 2) ℂ) : ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  if h : M.det = 0 then 1 else
    QuotientGroup.mk ⟨(M.det ^ (2⁻¹ : ℂ))⁻¹ • M, by
      have h2 : (M.det ^ (2⁻¹ : ℂ)) ^ 2 = M.det := by
        rw [← Complex.cpow_nat_mul]
        norm_num
      rw [det_smul, Fintype.card_fin, inv_pow, h2, inv_mul_cancel₀ h]⟩

/-- Two matrices of determinant one have the same class when they are proportional. -/
theorem mk_eq_mk_of_smul {A B : SL(2, ℂ)} {c : ℂ}
    (h : (A : Matrix (Fin 2) (Fin 2) ℂ) = c • (B : Matrix (Fin 2) (Fin 2) ℂ)) :
    (A : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = B := by
  have hc : c ^ 2 = 1 := by
    have := congrArg Matrix.det h
    rwa [det_smul, A.2, B.2, mul_one, Fintype.card_fin, eq_comm] at this
  rw [eq_comm, QuotientGroup.eq, SpecialLinearGroup.mem_center_iff]
  refine ⟨c, by simpa using hc, ?_⟩
  rw [SpecialLinearGroup.coe_mul, h, mul_smul_comm, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
    SpecialLinearGroup.coe_one, smul_one_eq_diagonal]
  rfl

/-- The class of a matrix is that of any multiple of it with determinant one. -/
theorem matrixClass_eq_mk {M : Matrix (Fin 2) (Fin 2) ℂ} {A : SL(2, ℂ)} {c : ℂ}
    (h : (A : Matrix (Fin 2) (Fin 2) ℂ) = c • M) : matrixClass M = A := by
  have h1 : c ^ 2 * M.det = 1 := by
    have := congrArg Matrix.det h
    rwa [det_smul, A.2, Fintype.card_fin, eq_comm] at this
  have hM : M.det ≠ 0 := right_ne_zero_of_mul_eq_one h1
  have hs : M.det ^ (2⁻¹ : ℂ) ≠ 0 := by simp [hM]
  rw [matrixClass, dif_neg hM]
  refine (mk_eq_mk_of_smul (c := c * M.det ^ (2⁻¹ : ℂ)) ?_).symm
  rw [h, smul_smul, mul_assoc, mul_inv_cancel₀ hs, mul_one]

/-- An invertible matrix has a multiple of determinant one, which represents its class. -/
theorem exists_mk_eq_matrixClass {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det ≠ 0) :
    ∃ (A : SL(2, ℂ)) (c : ℂ), c ≠ 0 ∧ (A : Matrix (Fin 2) (Fin 2) ℂ) = c • M ∧
      matrixClass M = A := by
  rw [matrixClass, dif_neg hM]
  exact ⟨_, _, inv_ne_zero (by simp [hM]), rfl, rfl⟩

/-- The class of a product is the product of the classes. -/
theorem matrixClass_mul {M N : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    matrixClass (M * N) = matrixClass M * matrixClass N := by
  obtain ⟨A, a, -, hA, h1⟩ := exists_mk_eq_matrixClass hM
  obtain ⟨B, b, -, hB, h2⟩ := exists_mk_eq_matrixClass hN
  rw [h1, h2, ← QuotientGroup.mk_mul]
  refine matrixClass_eq_mk (c := a * b) ?_
  rw [SpecialLinearGroup.coe_mul, hA, hB, smul_mul_smul_comm]

/-- Proportional matrices have the same class. -/
theorem matrixClass_smul {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    matrixClass (c • M) = matrixClass M := by
  obtain ⟨A, a, -, hA, h1⟩ := exists_mk_eq_matrixClass hM
  rw [h1]
  refine matrixClass_eq_mk (c := a * c⁻¹) ?_
  rw [hA, smul_smul, inv_mul_cancel_right₀ hc]

/-- The class is trivial exactly for the scalar matrices. -/
theorem matrixClass_eq_one_iff {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det ≠ 0) :
    matrixClass M = 1 ↔ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1 := by
  obtain ⟨A, a, ha, hA, h1⟩ := exists_mk_eq_matrixClass hM
  rw [h1, QuotientGroup.eq_one_iff, SpecialLinearGroup.mem_center_iff]
  have hij : ∀ i j, A.1 i j = a * M i j := fun i j => by rw [hA]; rfl
  constructor
  · rintro ⟨s, -, hs⟩
    have h := fun i j => (congrFun (congrFun hs i) j).trans (hij i j)
    refine ⟨?_, ?_, mul_left_cancel₀ ha ((h 0 0).symm.trans (h 1 1))⟩
    · simpa [ha] using h 0 1
    · simpa [ha] using h 1 0
  · rintro ⟨h01, h10, h00⟩
    have hd := A.2
    rw [Matrix.det_fin_two, hij, hij, hij, hij, h01, h10, h00] at hd
    refine ⟨a * M 0 0, ?_, ?_⟩
    · rw [Fintype.card_fin, h00]
      linear_combination hd
    · ext i j
      rw [hij]
      fin_cases i <;> fin_cases j <;> simp [h01, h10, h00]

/-- The class depends continuously on the matrix. -/
theorem continuous_matrixClass {X : Type*} [TopologicalSpace X]
    {M : X → Matrix (Fin 2) (Fin 2) ℂ} (hM : Continuous M) (h : ∀ x, (M x).det ≠ 0) :
    Continuous fun x => matrixClass (M x) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have hd : Continuous fun x => (M x).det := hM.matrix_det
  -- a square root of the determinant that is continuous at `x₀`
  let s : X → ℂ := fun x => ((M x).det / (M x₀).det) ^ (2⁻¹ : ℂ) * (M x₀).det ^ (2⁻¹ : ℂ)
  have hs2 : ∀ x, s x ^ 2 = (M x).det := fun x => by
    simp only [s]
    rw [mul_pow, ← Complex.cpow_nat_mul, ← Complex.cpow_nat_mul]
    norm_num [h x₀]
  have hs0 : ∀ x, s x ≠ 0 := fun x hx => h x (by rw [← hs2, hx, zero_pow two_ne_zero])
  have hs : ContinuousAt s x₀ := by
    refine ContinuousAt.mul ?_ continuousAt_const
    refine ContinuousAt.cpow (hd.continuousAt.div_const _) continuousAt_const ?_
    rw [div_self (h x₀)]
    exact Complex.one_mem_slitPlane
  let A : X → SL(2, ℂ) := fun x => ⟨(s x)⁻¹ • M x, by
    rw [det_smul, Fintype.card_fin, inv_pow, hs2, inv_mul_cancel₀ (h x)]⟩
  have hA : ContinuousAt A x₀ :=
    (Topology.IsInducing.subtypeVal.continuousAt_iff).2 ((hs.inv₀ (hs0 x₀)).smul hM.continuousAt)
  have he : (fun x => matrixClass (M x)) = fun x =>
      (A x : ProjectiveSpecialLinearGroup (Fin 2) ℂ) := funext fun x => matrixClass_eq_mk rfl
  rw [he]
  exact continuous_quot_mk.continuousAt.comp hA

end Hyperbolic

end
