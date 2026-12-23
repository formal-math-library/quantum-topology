import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Models
import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Pauli
import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.SelfAdjoint

/-!
# Self-adjoint matrices in blocks

A projection `P` of rank one in `ℂ²` and a metric in which its kernel and its image are orthogonal.
The blocks of a self-adjoint matrix can be multiplied with real numbers.

## Main definitions

* `SeidelSmith.splitMetric`: a metric in which the kernel and the image of `P` are orthogonal.
* `SeidelSmith.blockMatrix`: the blocks of `N` multiplied with numbers.
* `SeidelSmith.splitPauli`: the sphere of the self-adjoint matrices for this metric.
-/

open Matrix FurtherProofs.SeidelSmith
open scoped ContDiff ComplexConjugate ComplexOrder

noncomputable section

namespace SeidelSmith

variable {P N h : Matrix (Fin 2) (Fin 2) ℂ} {κ a e β γ : ℝ}

/-- A Hermitian metric in which the kernel and the image of the projection `P` are orthogonal. -/
def splitMetric (κ : ℝ) (P : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 - P)ᴴ * (1 - P) + κ • (Pᴴ * P)

theorem posDef_splitMetric (hκ : 0 < κ) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    (splitMetric κ P).PosDef := by
  have h1 := Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  have h2 := (Matrix.posSemidef_conjTranspose_mul_self P).smul hκ.le
  refine .of_dotProduct_mulVec_pos (h1.add h2).isHermitian fun x hx => ?_
  have h3 : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, star x ⬝ᵥ (Aᴴ * A) *ᵥ x = star (A *ᵥ x) ⬝ᵥ A *ᵥ x :=
    fun A => by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  rw [splitMetric, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, h3, h3]
  have h4 := dotProduct_star_self_nonneg ((1 - P) *ᵥ x)
  rcases eq_or_ne (P *ᵥ x) 0 with h5 | h5
  · have h6 : (1 - P) *ᵥ x ≠ 0 := by rwa [Matrix.sub_mulVec, Matrix.one_mulVec, h5, sub_zero]
    rw [h5, dotProduct_zero, smul_zero, add_zero]
    exact dotProduct_star_self_pos_iff.2 h6
  · exact add_pos_of_nonneg_of_pos h4 (smul_pos hκ (dotProduct_star_self_pos_iff.2 h5))

/-- The blocks of the matrix `N` for the projection `P`, multiplied with real numbers. -/
def blockMatrix (P N : Matrix (Fin 2) (Fin 2) ℂ) (a e β γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  a • (1 - P) + e • P + β • (P * N * (1 - P)) + γ • ((1 - P) * N * P)

section Projection

variable (hP : P * P = P)
include hP

theorem mul_one_sub_self : P * (1 - P) = 0 := by
  rw [mul_sub, mul_one, hP, sub_self]

theorem one_sub_mul_self : (1 - P) * P = 0 := by
  rw [sub_mul, one_mul, hP, sub_self]

theorem one_sub_mul_one_sub : (1 - P) * (1 - P) = 1 - P := by
  rw [mul_sub, mul_one, one_sub_mul_self hP, sub_zero]

/-- The matrix of blocks is self-adjoint if the metric is changed accordingly. -/
theorem isHermitian_splitMetric_mul (hN : (splitMetric 1 P * N).IsHermitian) :
    (splitMetric κ P * blockMatrix P N a e β (κ * β)).IsHermitian := by
  have h1 := mul_one_sub_self hP
  have h2 := one_sub_mul_self hP
  have h3 := one_sub_mul_one_sub hP
  rw [splitMetric, one_smul] at hN
  rw [splitMetric, blockMatrix]
  generalize 1 - P = R at h1 h2 h3 hN ⊢
  have h1' : ∀ x, P * (R * x) = 0 := fun x => by rw [← mul_assoc, h1, zero_mul]
  have h2' : ∀ x, R * (P * x) = 0 := fun x => by rw [← mul_assoc, h2, zero_mul]
  have h3' : ∀ x, R * (R * x) = R * x := fun x => by rw [← mul_assoc, h3]
  have h4' : ∀ x, P * (P * x) = P * x := fun x => by rw [← mul_assoc, hP]
  have h5 : Pᴴ * Pᴴ = Pᴴ := by rw [← Matrix.conjTranspose_mul, hP]
  have h6 : Pᴴ * Rᴴ = 0 := by rw [← Matrix.conjTranspose_mul, h2, Matrix.conjTranspose_zero]
  have h5' : ∀ x, Pᴴ * (Pᴴ * x) = Pᴴ * x := fun x => by rw [← mul_assoc, h5]
  have h6' : ∀ x, Pᴴ * (Rᴴ * x) = 0 := fun x => by rw [← mul_assoc, h6, zero_mul]
  -- the blocks of `N` are adjoint to each other
  have h7 := congrArg (fun m => Pᴴ * m * R) hN.eq
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
    mul_add, add_mul, mul_assoc, h1, h3, h5', h6', mul_zero, add_zero, zero_add] at h7
  have h8 := congrArg Matrix.conjTranspose h7
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc] at h8
  rw [Matrix.IsHermitian]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_conjTranspose, star_trivial, mul_add, add_mul, mul_assoc, Matrix.mul_smul,
    Matrix.smul_mul, h1, h1', h2, h2', h3, h3', hP, h4', mul_zero, add_zero, zero_add, smul_zero,
    ← h7, h8]
  module

/-- The blocks of the matrix. -/
theorem blockMatrix_blocks :
    (1 - P) * blockMatrix P N a e β γ * (1 - P) = a • (1 - P) ∧
      P * blockMatrix P N a e β γ * P = e • P ∧
      P * blockMatrix P N a e β γ * (1 - P) = β • (P * N * (1 - P)) ∧
      (1 - P) * blockMatrix P N a e β γ * P = γ • ((1 - P) * N * P) := by
  have h1 := mul_one_sub_self hP
  have h2 := one_sub_mul_self hP
  have h3 := one_sub_mul_one_sub hP
  rw [blockMatrix]
  generalize 1 - P = R at h1 h2 h3 ⊢
  have h1' : ∀ x, P * (R * x) = 0 := fun x => by rw [← mul_assoc, h1, zero_mul]
  have h2' : ∀ x, R * (P * x) = 0 := fun x => by rw [← mul_assoc, h2, zero_mul]
  have h3' : ∀ x, R * (R * x) = R * x := fun x => by rw [← mul_assoc, h3]
  have h4' : ∀ x, P * (P * x) = P * x := fun x => by rw [← mul_assoc, hP]
  simp only [mul_add, add_mul, mul_assoc, Matrix.mul_smul, Matrix.smul_mul, h1, h1', h2, h2', h3,
    h3', hP, h4', mul_zero, add_zero, zero_add, smul_zero, and_self]

end Projection

section RankOne

variable (htr : P.trace = 1) (hdet : P.det = 0)
include htr hdet

theorem trace_mul_blockMatrix : ((1 - P) * blockMatrix P N a e β γ).trace = a ∧
    (P * blockMatrix P N a e β γ).trace = e := by
  have hP := mul_self_of_trace_eq_one htr hdet
  obtain ⟨h1, h2, -⟩ := blockMatrix_blocks (N := N) (a := a) (e := e) (β := β) (γ := γ) hP
  constructor
  · have h3 : ((1 - P) * blockMatrix P N a e β γ).trace =
        ((1 - P) * blockMatrix P N a e β γ * (1 - P)).trace := by
      rw [Matrix.trace_mul_comm (_ * _), ← Matrix.mul_assoc, one_sub_mul_one_sub hP]
    rw [h3, h1, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, htr]
    norm_num
  · have h3 : (P * blockMatrix P N a e β γ).trace = (P * blockMatrix P N a e β γ * P).trace := by
      rw [Matrix.trace_mul_comm (_ * _), ← Matrix.mul_assoc, hP]
    rw [h3, h2, Matrix.trace_smul, htr]
    simp

/-- The diagonal blocks of a matrix. -/
theorem eq_blocks (N : Matrix (Fin 2) (Fin 2) ℂ) : N = ((1 - P) * N).trace • (1 - P) +
    (P * N).trace • P + (P * N * (1 - P) + (1 - P) * N * P) := by
  have h1 := mul_mul_of_det_eq_zero hdet N
  have h2 : (1 - P).det = 0 := by
    have h := det_smul_add_smul_add htr hdet 1 0 0
    simpa using h
  have h3 := mul_mul_of_det_eq_zero h2 N
  rw [← h1, ← h3]
  noncomm_ring

/-- The traces of the mixed blocks. -/
theorem trace_mul_mixed (x y : ℂ) :
    (P * (x • (P * N * (1 - P)) + y • ((1 - P) * N * P))).trace = 0 ∧
      ((1 - P) * (x • (P * N * (1 - P)) + y • ((1 - P) * N * P))).trace = 0 := by
  have hP := mul_self_of_trace_eq_one htr hdet
  have h1 := mul_one_sub_self hP
  have h2 := one_sub_mul_self hP
  constructor
  · rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, hP, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2]
    simp
  · rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, one_sub_mul_one_sub hP, Matrix.trace_add,
      Matrix.trace_smul _ (_ * P), Matrix.trace_mul_comm _ P, ← Matrix.mul_assoc, h1]
    simp

/-- The determinant of the matrix of blocks. -/
theorem det_blockMatrix (hN : N.trace = 0) (hN' : N.det = -1) :
    (blockMatrix P N a e β γ).det = a * e + β * γ * (((1 - P) * N).trace ^ 2 - 1) := by
  have hP := mul_self_of_trace_eq_one htr hdet
  have h1 := mul_one_sub_self hP
  have h2 := one_sub_mul_self hP
  have h3 := one_sub_mul_one_sub hP
  -- the product of the mixed blocks
  have h4 : (P * N * (1 - P) + (1 - P) * N * P).det = ((1 - P) * N).trace ^ 2 - 1 := by
    have h4 := trace_mul_mixed (N := N) htr hdet 1 1
    have h5 := congrArg Matrix.det (eq_blocks htr hdet N)
    rw [det_smul_add_smul_add htr hdet] at h5
    simp only [one_smul] at h4
    rw [h4.1, h4.2, hN'] at h5
    have h6 : (P * N).trace = -((1 - P) * N).trace := by
      rw [sub_mul, one_mul, Matrix.trace_sub, hN, zero_sub, neg_neg]
    rw [h6] at h5
    linear_combination -h5
  have h5 : (β : ℂ) • (P * N * (1 - P)) + (γ : ℂ) • ((1 - P) * N * P) =
      ((γ : ℂ) • (1 - P) + (β : ℂ) • P + 0) * (P * N * (1 - P) + (1 - P) * N * P) := by
    rw [add_zero, add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h1, h2, h3, hP]
    simp [add_comm]
  have h6 : blockMatrix P N a e β γ = (a : ℂ) • (1 - P) + (e : ℂ) • P +
      ((β : ℂ) • (P * N * (1 - P)) + (γ : ℂ) • ((1 - P) * N * P)) := by
    simp only [blockMatrix, Complex.coe_smul, add_assoc]
  rw [h6, det_smul_add_smul_add htr hdet, (trace_mul_mixed htr hdet β γ).1,
    (trace_mul_mixed htr hdet β γ).2, h5, Matrix.det_mul, det_smul_add_smul_add htr hdet, h4,
    Matrix.mul_zero, Matrix.mul_zero, Matrix.trace_zero, Matrix.det_zero]
  ring

omit htr hdet in
/-- The projection is self-adjoint for the metric in which its kernel is orthogonal to its image. -/
theorem isHermitian_splitMetric_mul_one_sub (hP : P * P = P) :
    (splitMetric 1 P * (1 - P)).IsHermitian := by
  rw [splitMetric, one_smul, add_mul, Matrix.mul_assoc, Matrix.mul_assoc, one_sub_mul_one_sub hP,
    mul_one_sub_self hP, Matrix.mul_zero, add_zero]
  exact (Matrix.posSemidef_conjTranspose_mul_self (1 - P)).isHermitian

/-- The entry of a self-adjoint matrix is real and lies between `-1` and `1`. -/
theorem trace_one_sub_mul (hN : N.trace = 0) (hN' : N.det = -1)
    (hh : (splitMetric 1 P * N).IsHermitian) :
    ((1 - P) * N).trace = (((1 - P) * N).trace.re : ℂ) ∧ |((1 - P) * N).trace.re| ≤ 1 := by
  have hP := mul_self_of_trace_eq_one htr hdet
  have hpos := posDef_splitMetric one_pos P
  have h4 : ((1 - P) * N).trace = (((1 - P) * N).trace.re : ℂ) :=
    (Complex.conj_eq_iff_re.1
      (star_trace_mul hpos (isHermitian_splitMetric_mul_one_sub hP) hh)).symm
  refine ⟨h4, ?_⟩
  -- the mixed blocks form a self-adjoint matrix of trace zero
  let m := blockMatrix P N 0 0 1 (1 * 1)
  have h5 : m = (splitMetric 1 P)⁻¹ * mᴴ * splitMetric 1 P :=
    eq_adjoint hpos (isHermitian_splitMetric_mul hP hh)
  have h6 : (m * m).trace = (2 * (1 - ((1 - P) * N).trace.re ^ 2) : ℝ) := by
    have h6 : m.trace = 0 := by
      obtain ⟨h7, h8⟩ := trace_mul_blockMatrix (N := N) (a := 0) (e := 0) (β := 1) (γ := 1 * 1)
        htr hdet
      rw [← one_mul m, ← sub_add_cancel 1 P, add_mul, Matrix.trace_add]
      exact (congrArg₂ (· + ·) h7 h8).trans (by simp)
    rw [mul_self_fin_two, h6, det_blockMatrix htr hdet hN hN', Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_one, h4]
    simp
    ring
  have h7 : 0 ≤ (m * m).trace.re := by
    rcases eq_or_ne m 0 with h8 | h8
    · simp [h8]
    · nth_rewrite 2 [h5]
      exact (trace_mul_adjoint_pos hpos h8).le
  rw [h6, Complex.ofReal_re] at h7
  rw [← sq_le_one_iff_abs_le_one]
  linarith

end RankOne

/-- The matrices of trace zero that are self-adjoint for the metric in which the kernel of `P` is
orthogonal to its image. -/
def splitPauli (P : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  metricPauli (splitMetric 1 P) v

/-- The entry of this matrix along the kernel of `P`. -/
def splitEntry (P : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((1 - P) * splitPauli P v).trace.re

/-- The matrices of the unit sphere. -/
theorem splitPauli_spec (P : Matrix (Fin 2) (Fin 2) ℂ) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ‖v‖ = 1) : (splitPauli P v).trace = 0 ∧ (splitPauli P v).det = -1 ∧
      (splitMetric 1 P * splitPauli P v).IsHermitian := by
  have h := posDef_splitMetric one_pos P
  refine ⟨trace_metricPauli h v, ?_, isHermitian_mul_metricPauli h v⟩
  rw [splitPauli, det_metricPauli h, hv]
  simp

/-- The entry along the kernel of a projection of rank one is real and lies between `-1` and `1`. -/
theorem splitEntry_spec {P : Matrix (Fin 2) (Fin 2) ℂ} (htr : P.trace = 1) (hdet : P.det = 0)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    ((1 - P) * splitPauli P v).trace = splitEntry P v ∧ |splitEntry P v| ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := splitPauli_spec P hv
  exact trace_one_sub_mul htr hdet h1 h2 h3

end SeidelSmith
