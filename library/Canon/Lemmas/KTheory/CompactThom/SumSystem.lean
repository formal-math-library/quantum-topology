/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.SymbolClass
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Module

/-!
# The linear system of a sum of two symbols

The graph of the sum of two symbols at a pair of points, compared with the products of the graphs
of the two, leads to a linear system for four matrices whose only solution is zero.

## Main results

* `KTheory.CompactThom.eq_zero_of_sum_system`: the system at two finite points.
* `KTheory.CompactThom.kronecker_mulVec_uncurry`: Kronecker products applied to matrices.
-/

open Matrix
open scoped Kronecker

namespace KTheory.CompactThom

/-- A Kronecker product applied to the entries of a matrix. -/
theorem kronecker_mulVec_uncurry {l m n p : Type*} [Fintype m] [Fintype p] (A : Matrix l m ℂ)
    (B : Matrix n p ℂ) (X : Matrix m p ℂ) (i : l × n) :
    ((A ⊗ₖ B) *ᵥ fun j => X j.1 j.2) i = (A * X * Bᵀ) i.1 i.2 := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, mul_apply,
    transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- A factor with a scalar product on the left. -/
theorem mul_mul_of_mul_eq_smul {l m n : Type*} [Fintype l] [DecidableEq l] [Fintype m]
    {K : Matrix l m ℂ} {M : Matrix m l ℂ} {r : ℂ} (h : K * M = r • 1) (X : Matrix l n ℂ) :
    K * (M * X) = r • X := by
  rw [← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.one_mul]

/-- A factor with a scalar product on the right. -/
theorem mul_mul_of_mul_eq_smul' {l m n : Type*} [Fintype l] [DecidableEq l] [Fintype m]
    {K : Matrix l m ℂ} {M : Matrix m l ℂ} {r : ℂ} (h : K * M = r • 1) (X : Matrix n l ℂ) :
    X * K * M = r • X := by
  rw [Matrix.mul_assoc, h, Matrix.mul_smul, Matrix.mul_one]

variable {ι κ ι' κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ι']
  [DecidableEq ι'] [Fintype κ'] [DecidableEq κ'] {M : Matrix κ ι ℂ} {K : Matrix ι κ ℂ}
  {L : Matrix ι' κ' ℂ} {J : Matrix κ' ι' ℂ} {w v : ℝ}

/-- The only solution of the system at two finite points is zero. -/
theorem eq_zero_of_sum_system (hw : 0 ≤ w) (hv : 0 ≤ v) (hKM : K * M = (w : ℂ) • 1)
    (hMK : M * K = (w : ℂ) • 1) (hLJ : L * J = (v : ℂ) • 1) (hJL : J * L = (v : ℂ) • 1)
    {a : Matrix ι ι' ℂ} {b : Matrix κ κ' ℂ} {f : Matrix κ ι' ℂ} {g : Matrix ι κ' ℂ}
    (h₁ : a + K * (M * a + f) + (a * L + g) * J = 0)
    (h₂ : b - (M * a + f) * L + M * (a * L + g) = 0)
    (h₃ : (a * L - g) + K * (M * a * L + b) = 0) (h₄ : (M * a - f) + (M * a * L - b) * J = 0) :
    a = 0 ∧ b = 0 ∧ f = 0 ∧ g = 0 := by
  have hg : g = (1 + (w : ℂ)) • (a * L) + K * b := by
    rw [Matrix.mul_add, Matrix.mul_assoc M, mul_mul_of_mul_eq_smul hKM] at h₃
    linear_combination (norm := module) -h₃
  have hf : f = (1 + (v : ℂ)) • (M * a) - b * J := by
    rw [Matrix.sub_mul, mul_mul_of_mul_eq_smul' hLJ] at h₄
    linear_combination (norm := module) -h₄
  subst hf hg
  have ha : (1 + 2 * (w : ℂ) + 2 * (v : ℂ) + 2 * (w : ℂ) * v) • a = 0 := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      mul_mul_of_mul_eq_smul hKM, mul_mul_of_mul_eq_smul' hLJ, Matrix.mul_assoc K] at h₁
    linear_combination (norm := module) h₁
  obtain rfl : a = 0 := (smul_eq_zero.1 ha).resolve_left <| by
    exact_mod_cast (show (0 : ℝ) < 1 + 2 * w + 2 * v + 2 * w * v by positivity).ne'
  have hb : (1 + (w : ℂ) + v) • b = 0 := by
    simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, zero_add, zero_sub, Matrix.neg_mul,
      mul_mul_of_mul_eq_smul hMK, mul_mul_of_mul_eq_smul' hJL] at h₂
    linear_combination (norm := module) h₂
  obtain rfl : b = 0 := (smul_eq_zero.1 hb).resolve_left <| by
    exact_mod_cast (show (0 : ℝ) < 1 + w + v by positivity).ne'
  simp

section Graph

variable {G X n : Type*} [Group G] [TopologicalSpace X] [MulAction G X] {ρ : G →* Matrix ι ι ℂ}
  {π : G →* Matrix κ κ ℂ} {c : X → Matrix κ ι ℂ} {q : X → ℝ} (hc : IsProperSymbol ρ π c q) {x : X}
  {Z : Matrix (ι ⊕ κ) n ℂ}

include hc

/-- The rows of a matrix kept by the graph projection at a finite point. -/
theorem rows_eq_of_graphValue_mul (h : IsProperSymbol.graphValue c q x * Z = Z) :
    Z.submatrix Sum.inr id = c x * Z.submatrix Sum.inl id :=
  Matrix.ext fun k j => congrFun (hc.eq_mulVec_of_graphValue (x := x) (v := fun u => Z u j)
    (funext fun u => congrFun (congrFun h u) j)) k

/-- The rows of a matrix killed by the graph projection at a finite point. -/
theorem rows_add_eq_zero_of_graphValue_mul (h : IsProperSymbol.graphValue c q x * Z = 0) :
    Z.submatrix Sum.inl id + (c x)ᴴ * Z.submatrix Sum.inr id = 0 :=
  Matrix.ext fun i j => congrFun (hc.add_eq_zero_of_graphValue (x := x) (v := fun u => Z u j)
    (funext fun u => congrFun (congrFun h u) j)) i

end Graph

section Infinity

variable {n : Type*} {Z : Matrix (ι ⊕ κ) n ℂ}

omit [DecidableEq ι] in
/-- The rows of a matrix kept by the graph projection at infinity. -/
theorem rows_eq_zero_of_fromBlocks_mul
    (h : fromBlocks (0 : Matrix ι ι ℂ) 0 0 (1 : Matrix κ κ ℂ) * Z = Z) :
    Z.submatrix Sum.inl id = 0 := by
  ext i j
  have h' := congrFun (congrFun h (Sum.inl i)) j
  simpa [mul_apply, Fintype.sum_sum_type] using h'.symm

omit [DecidableEq ι] in
/-- The rows of a matrix killed by the graph projection at infinity. -/
theorem rows_eq_zero_of_fromBlocks_mul'
    (h : fromBlocks (0 : Matrix ι ι ℂ) 0 0 (1 : Matrix κ κ ℂ) * Z = 0) :
    Z.submatrix Sum.inr id = 0 := by
  ext k j
  have h' := congrFun (congrFun h (Sum.inr k)) j
  simpa [mul_apply, Fintype.sum_sum_type, one_apply] using h'

end Infinity

end KTheory.CompactThom
