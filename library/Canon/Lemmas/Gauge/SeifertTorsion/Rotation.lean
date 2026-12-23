/-
Determinants attached to a rotation of finite order of Euclidean 3-space with a given axis.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Rotations of finite order

The local system of a representation in `SU(2)` takes each exceptional fibre generator of a
Seifert manifold to a rotation of `ℝ³` of finite order.  This file collects what its torsion
needs about one such rotation `P` with unit axis `a` and `P ^ q = 1`: the sum of its powers is
`q` times the projection to the axis, and the determinant of `P ^ c - 1 + σ a aᵀ` is
`σ (3 - trace (P ^ c))`, which is non-zero unless `P ^ c = 1`.

* `Gauge.SeifertTorsion.IsAxis`: the hypotheses on `P`, `a` and `q`.
* `Gauge.SeifertTorsion.IsAxis.sum_pow`, `Gauge.SeifertTorsion.IsAxis.det_pow_sub_one_add`,
  `Gauge.SeifertTorsion.IsAxis.trace_pow_lt_three`.
-/

open Matrix

namespace Gauge.SeifertTorsion

/-- The matrix `P` is a rotation of `ℝ³` of order dividing `q ≠ 0` whose fixed vectors are the
multiples of the unit vector `a`. -/
structure IsAxis (P : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3 → ℝ) (q : ℕ) : Prop where
  /-- The matrix is orthogonal. -/
  orth : Pᵀ * P = 1
  /-- It preserves the orientation. -/
  det_eq_one : P.det = 1
  /-- It fixes the axis. -/
  mulVec_axis : P *ᵥ a = a
  /-- The axis vector is a unit vector. -/
  dotProduct_self : a ⬝ᵥ a = 1
  /-- Its fixed vectors lie on the axis. -/
  exists_eq_smul : ∀ v, P *ᵥ v = v → ∃ t : ℝ, v = t • a
  /-- Its order divides `q`. -/
  pow_eq_one : P ^ q = 1
  /-- The number `q` is not zero. -/
  ne_zero : q ≠ 0

/-- The determinant of a rank one change of a 3-by-3 matrix. -/
theorem det_add_smul_vecMulVec (B : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (u v : Fin 3 → ℝ) :
    (B + t • vecMulVec u v).det = B.det + t * (v ⬝ᵥ B.adjugate *ᵥ u) := by
  simp [det_fin_three, adjugate_fin_three, dotProduct, Matrix.mulVec, vecMulVec_apply,
    Fin.sum_univ_three]
  ring

/-- The adjugate of `A - 1` for a 3-by-3 matrix `A`. -/
theorem adjugate_sub_one (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (A - 1).adjugate = A.adjugate + A + (1 - A.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjugate_fin_three, trace_fin_three] <;> ring

namespace IsAxis

variable {P : Matrix (Fin 3) (Fin 3) ℝ} {a : Fin 3 → ℝ} {q : ℕ} (h : IsAxis P a q)
include h

/-- Every power fixes the axis. -/
theorem pow_mulVec_axis (k : ℕ) : (P ^ k) *ᵥ a = a := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h.mulVec_axis, ih]

/-- The axis is fixed from the left. -/
theorem vecMul_axis : a ᵥ* P = a := by
  conv_lhs => rw [← h.mulVec_axis]
  rw [← mulVec_transpose, mulVec_mulVec, h.orth, one_mulVec]

/-- The axis is fixed from the left by every power. -/
theorem vecMul_pow_axis (k : ℕ) : a ᵥ* (P ^ k) = a := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← vecMul_vecMul, ih, h.vecMul_axis]

/-- Every power is orthogonal. -/
theorem orth_pow (k : ℕ) : (P ^ k)ᵀ * P ^ k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (P ^ k), ih,
      Matrix.one_mul, h.orth]

/-- The sum of the powers below `q` is `q` times the projection to the axis. -/
theorem sum_pow : ∑ k ∈ Finset.range q, P ^ k = (q : ℝ) • vecMulVec a a := by
  have hfix : P * (∑ k ∈ Finset.range q, P ^ k) = ∑ k ∈ Finset.range q, P ^ k := by
    have h1 := mul_geom_sum P q
    rwa [h.pow_eq_one, sub_self, sub_mul, one_mul, sub_eq_zero] at h1
  have hax : a ᵥ* (∑ k ∈ Finset.range q, P ^ k) = (q : ℝ) • a := by
    rw [vecMul_sum, Finset.sum_congr rfl fun k _ => h.vecMul_pow_axis k, Finset.sum_const,
      Finset.card_range, Nat.cast_smul_eq_nsmul]
  set N := ∑ k ∈ Finset.range q, P ^ k
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨t, ht⟩ := h.exists_eq_smul (N *ᵥ v) (by rw [mulVec_mulVec, hfix])
  have h2 : t = (q : ℝ) * (a ⬝ᵥ v) := by
    have := congrArg (a ⬝ᵥ ·) ht
    simp only [dotProduct_mulVec, hax, dotProduct_smul, h.dotProduct_self, smul_dotProduct,
      smul_eq_mul, mul_one] at this
    exact this.symm
  rw [ht, h2, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

/-- The trace of a power which is not trivial is less than three. -/
theorem trace_pow_lt_three {c : ℕ} (hne : P ^ c ≠ 1) :
    (P ^ c).trace < 3 := by
  set Q := P ^ c with hQ
  have h1 : ((Q - 1)ᵀ * (Q - 1)).trace = 2 * (3 - Q.trace) := by
    simp [Matrix.sub_mul, Matrix.mul_sub, h.orth_pow, hQ, trace_sub, trace_transpose,
      transpose_sub, -transpose_pow]
    ring
  have h2 : 0 < ((Q - 1)ᵀ * (Q - 1)).trace := by
    refine lt_of_le_of_ne ?_ fun h0 => hne (sub_eq_zero.1 ?_)
    · simp only [Matrix.trace, diag_apply, mul_apply, transpose_apply]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
    · simp only [Matrix.trace, diag_apply, mul_apply, transpose_apply] at h0
      ext i j
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
        mul_self_nonneg ((Q - 1) l k)).1 h0.symm j (Finset.mem_univ j)
      exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
        mul_self_nonneg ((Q - 1) l j)).1 h1 i (Finset.mem_univ i))
  linarith

/-- The determinant of `P ^ c - 1 + t a aᵀ` is `t (3 - trace (P ^ c))`. -/
theorem det_pow_sub_one_add (c : ℕ) (t : ℝ) :
    (P ^ c - 1 + t • vecMulVec a a).det = t * (3 - (P ^ c).trace) := by
  set Q := P ^ c with hQ
  have hdet : (Q - 1).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨a, fun ha => ?_, ?_⟩
    · simpa [ha] using h.dotProduct_self
    · rw [sub_mulVec, hQ, h.pow_mulVec_axis, one_mulVec, sub_self]
  have hadj : Q.adjugate = Qᵀ := by
    have h1 := mul_adjugate Q
    rw [hQ, det_pow, h.det_eq_one, one_pow, one_smul, ← hQ] at h1
    calc Q.adjugate = Qᵀ * Q * Q.adjugate := by rw [h.orth_pow, one_mul]
      _ = Qᵀ := by rw [Matrix.mul_assoc, h1, mul_one]
  rw [det_add_smul_vecMulVec, hdet, zero_add, adjugate_sub_one, hadj, add_mulVec, add_mulVec,
    smul_mulVec, one_mulVec, mulVec_transpose, hQ, h.vecMul_pow_axis, h.pow_mulVec_axis,
    dotProduct_add, dotProduct_add, dotProduct_smul, h.dotProduct_self]
  rw [smul_eq_mul]
  ring

end IsAxis

end Gauge.SeifertTorsion
