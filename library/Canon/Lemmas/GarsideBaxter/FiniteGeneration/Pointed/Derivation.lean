import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

/-!
# Skew derivations of a free algebra with a diagonal braiding

A braiding matrix `q` gives two families of skew derivations of the free algebra: the right ones
with `∂ i (u v) = ∂ i u * σ i v + u * ∂ i v` and the left ones with
`∂' i (u v) = ∂' i u * v + τ i u * ∂' i v`, both sending `x j` to `δ i j`.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.scaleHom`: `x j ↦ c j • x j`.
* `GarsideBaxter.FiniteGeneration.Pointed.rightD`, `GarsideBaxter.FiniteGeneration.Pointed.leftD`:
  the derivations.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.rightD_mul`, `leftD_mul`: the rules of Leibniz.
* `GarsideBaxter.FiniteGeneration.Pointed.leftD_rightD`: the two families commute.
-/

noncomputable section

open FreeAlgebra

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι : Type*} [Field k]

/-- The endomorphism multiplying the `j`-th generator by `c j`. -/
def scaleHom (c : ι → k) : FreeAlgebra k ι →ₐ[k] FreeAlgebra k ι :=
  lift k fun j => c j • FreeAlgebra.ι k j

@[simp]
theorem scaleHom_ι (c : ι → k) (j : ι) :
    scaleHom c (FreeAlgebra.ι k j) = c j • FreeAlgebra.ι k j := by
  simp only [scaleHom, lift_ι_apply]

/-- Scalings commute. -/
theorem scaleHom_comm (c c' : ι → k) (u : FreeAlgebra k ι) :
    scaleHom c (scaleHom c' u) = scaleHom c' (scaleHom c u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]
  | grade1 j => simp only [scaleHom_ι, map_smul, smul_smul, mul_comm]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Scalings compose by multiplying the scalars. -/
theorem scaleHom_scaleHom (c c' : ι → k) (u : FreeAlgebra k ι) :
    scaleHom c (scaleHom c' u) = scaleHom (c * c') u := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]
  | grade1 j => simp only [scaleHom_ι, map_smul, smul_smul, Pi.mul_apply, mul_comm]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The scaling by ones is the identity. -/
@[simp]
theorem scaleHom_one (u : FreeAlgebra k ι) : scaleHom (1 : ι → k) u = u := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]
  | grade1 j => simp only [scaleHom_ι, Pi.one_apply, one_smul]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

variable [DecidableEq ι]

/-- The map `u ↦ !![u, ∂ i u; 0, σ i u]`. -/
def rightHom (q : ι → ι → k) (i : ι) :
    FreeAlgebra k ι →ₐ[k] Matrix (Fin 2) (Fin 2) (FreeAlgebra k ι) :=
  lift k fun j => !![FreeAlgebra.ι k j, if j = i then 1 else 0; 0, q i j • FreeAlgebra.ι k j]

/-- The map `u ↦ !![τ i u, ∂' i u; 0, u]`. -/
def leftHom (q : ι → ι → k) (i : ι) :
    FreeAlgebra k ι →ₐ[k] Matrix (Fin 2) (Fin 2) (FreeAlgebra k ι) :=
  lift k fun j => !![q j i • FreeAlgebra.ι k j, if j = i then 1 else 0; 0, FreeAlgebra.ι k j]

/-- The right skew derivation at `i`. -/
def rightD (q : ι → ι → k) (i : ι) : FreeAlgebra k ι →ₗ[k] FreeAlgebra k ι :=
  Matrix.entryLinearMap k (FreeAlgebra k ι) 0 1 ∘ₗ (rightHom q i).toLinearMap

/-- The left skew derivation at `i`. -/
def leftD (q : ι → ι → k) (i : ι) : FreeAlgebra k ι →ₗ[k] FreeAlgebra k ι :=
  Matrix.entryLinearMap k (FreeAlgebra k ι) 0 1 ∘ₗ (leftHom q i).toLinearMap

variable (q : ι → ι → k) (i : ι)

/-- The matrix homomorphism that defines the right derivation. -/
theorem rightHom_apply (u : FreeAlgebra k ι) :
    rightHom q i u = !![u, rightD q i u; 0, scaleHom (q i) u] := by
  have h : ∀ u, rightHom q i u 0 0 = u ∧ rightHom q i u 1 0 = 0 ∧
      rightHom q i u 1 1 = scaleHom (q i) u := by
    intro u
    induction u using FreeAlgebra.induction with
    | grade0 r => simp [Matrix.algebraMap_matrix_apply]
    | grade1 j => simp [rightHom]
    | mul a b ha hb => simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
    | add a b ha hb => simp [map_add, ha, hb]
  obtain ⟨h₀, h₁, h₂⟩ := h u
  ext r s
  fin_cases r <;> fin_cases s <;> simp [rightD, h₀, h₁, h₂]

/-- The matrix homomorphism that defines the left derivation. -/
theorem leftHom_apply (u : FreeAlgebra k ι) :
    leftHom q i u = !![scaleHom (fun j => q j i) u, leftD q i u; 0, u] := by
  have h : ∀ u, leftHom q i u 0 0 = scaleHom (fun j => q j i) u ∧ leftHom q i u 1 0 = 0 ∧
      leftHom q i u 1 1 = u := by
    intro u
    induction u using FreeAlgebra.induction with
    | grade0 r => simp [Matrix.algebraMap_matrix_apply]
    | grade1 j => simp [leftHom]
    | mul a b ha hb => simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
    | add a b ha hb => simp [map_add, ha, hb]
  obtain ⟨h₀, h₁, h₂⟩ := h u
  ext r s
  fin_cases r <;> fin_cases s <;> simp [leftD, h₀, h₁, h₂]

@[simp]
theorem rightD_ι (j : ι) : rightD q i (FreeAlgebra.ι k j) = if j = i then 1 else 0 := by
  simp [rightD, rightHom]

@[simp]
theorem leftD_ι (j : ι) : leftD q i (FreeAlgebra.ι k j) = if j = i then 1 else 0 := by
  simp [leftD, leftHom]

@[simp]
theorem rightD_algebraMap (r : k) : rightD q i (algebraMap k _ r) = 0 := by
  simp [rightD, Matrix.algebraMap_matrix_apply]

@[simp]
theorem leftD_algebraMap (r : k) : leftD q i (algebraMap k _ r) = 0 := by
  simp [leftD, Matrix.algebraMap_matrix_apply]

/-- The rule of Leibniz on the right. -/
theorem rightD_mul (u v : FreeAlgebra k ι) :
    rightD q i (u * v) = rightD q i u * scaleHom (q i) v + u * rightD q i v := by
  have h := congrFun (congrFun ((map_mul (rightHom q i) u v).trans (by
    rw [rightHom_apply, rightHom_apply])) 0) 1
  simpa [rightHom_apply, Matrix.mul_apply, Fin.sum_univ_two, add_comm] using h

/-- The rule of Leibniz on the left. -/
theorem leftD_mul (u v : FreeAlgebra k ι) :
    leftD q i (u * v) = leftD q i u * v + scaleHom (fun j => q j i) u * leftD q i v := by
  have h := congrFun (congrFun ((map_mul (leftHom q i) u v).trans (by
    rw [leftHom_apply, leftHom_apply])) 0) 1
  simpa [leftHom_apply, Matrix.mul_apply, Fin.sum_univ_two, add_comm] using h

/-- A scaling commutes with a right derivation up to its scalar at that index. -/
theorem rightD_scaleHom (c : ι → k) (u : FreeAlgebra k ι) :
    rightD q i (scaleHom c u) = c i • scaleHom c (rightD q i u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes, rightD_algebraMap, map_zero, smul_zero]
  | grade1 j => by_cases h : j = i <;> simp [h]
  | mul a b ha hb =>
    rw [map_mul, rightD_mul, rightD_mul, ha, hb, scaleHom_comm (q i) c, map_add, map_mul, map_mul,
      smul_add, smul_mul_assoc, mul_smul_comm]
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]

/-- A scaling commutes with a left derivation up to its scalar at that index. -/
theorem leftD_scaleHom (c : ι → k) (u : FreeAlgebra k ι) :
    leftD q i (scaleHom c u) = c i • scaleHom c (leftD q i u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes, leftD_algebraMap, map_zero, smul_zero]
  | grade1 j => by_cases h : j = i <;> simp [h]
  | mul a b ha hb =>
    rw [map_mul, leftD_mul, leftD_mul, ha, hb, scaleHom_comm (fun j => q j i) c, map_add, map_mul,
      map_mul, smul_add, smul_mul_assoc, mul_smul_comm]
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]

/-- Left and right derivations commute. -/
theorem leftD_rightD (j : ι) (u : FreeAlgebra k ι) :
    leftD q i (rightD q j u) = rightD q j (leftD q i u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp only [rightD_algebraMap, leftD_algebraMap, map_zero]
  | grade1 l =>
    rw [rightD_ι, leftD_ι]
    rw [← map_one (algebraMap k (FreeAlgebra k ι))]
    split_ifs <;> simp only [rightD_algebraMap, leftD_algebraMap, map_zero]
  | mul a b ha hb =>
    simp only [rightD_mul, leftD_mul, map_add, ha, hb, leftD_scaleHom, rightD_scaleHom,
      mul_smul_comm, smul_mul_assoc]
    abel
  | add a b ha hb => simp only [map_add, ha, hb]

end GarsideBaxter.FiniteGeneration.Pointed
