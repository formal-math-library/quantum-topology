/-
Matrices of bounded trace move some point of hyperbolic 3-space by a bounded distance.
-/
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Displacement of matrices of bounded trace

A matrix of `SL(2, ℂ)` is conjugate to a lower triangular one whose off-diagonal entry has absolute
value at most `1`; a bound on the trace bounds the diagonal, so that the conjugate moves the base
point by a bounded distance.

## Main results

* `Hyperbolic.exists_dist_smul_le_of_norm_trace_le`: a matrix of trace of absolute value at most
  `B` moves some point by at most `(B + 1) ^ 2 + 1`.
* `Hyperbolic.exists_smul_eq_basePoint`: every point is carried to the base point by a matrix.
-/

open Matrix Complex Filter

namespace Hyperbolic

open UpperHalfSpace

/-- The hyperbolic cosine of a non-negative number is at least the number. -/
theorem le_cosh_self {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  linarith [Real.quadratic_le_exp_of_nonneg hx, Real.add_one_le_exp (-x), sq_nonneg (x - 2)]

/-- The entries of a conjugate of a matrix of `SL(2, ℂ)`. -/
theorem conj_entries (g A : SpecialLinearGroup (Fin 2) ℂ) :
    (g⁻¹ * A * g) 0 1 = (g 1 1 * A 0 0 - g 0 1 * A 1 0) * g 0 1 +
        (g 1 1 * A 0 1 - g 0 1 * A 1 1) * g 1 1 ∧
      (g⁻¹ * A * g) 1 0 = (-g 1 0 * A 0 0 + g 0 0 * A 1 0) * g 0 0 +
        (-g 1 0 * A 0 1 + g 0 0 * A 1 1) * g 1 0 ∧
      (g⁻¹ * A * g) 0 0 = (g 1 1 * A 0 0 - g 0 1 * A 1 0) * g 0 0 +
        (g 1 1 * A 0 1 - g 0 1 * A 1 1) * g 1 0 ∧
      (g⁻¹ * A * g) 1 1 = (-g 1 0 * A 0 0 + g 0 0 * A 1 0) * g 0 1 +
        (-g 1 0 * A 0 1 + g 0 0 * A 1 1) * g 1 1 := by
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, Matrix.mul_apply,
    Fin.sum_univ_two, adjugate_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_fin_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | ring

/-- Every matrix of `SL(2, ℂ)` is conjugate to one whose upper right entry vanishes. -/
theorem exists_conj_apply_zero_one_eq_zero (A : SpecialLinearGroup (Fin 2) ℂ) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ, (g⁻¹ * A * g) 0 1 = 0 := by
  by_cases hc : A 1 0 = 0
  · let g : SpecialLinearGroup (Fin 2) ℂ := ⟨!![0, 1; -1, 0], by simp⟩
    have e : g 0 0 = 0 ∧ g 0 1 = 1 ∧ g 1 0 = -1 ∧ g 1 1 = 0 := ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨g, ?_⟩
    rw [(conj_entries g A).1, e.2.1, e.2.2.2, hc]
    ring
  obtain ⟨w, hw⟩ :=
    IsAlgClosed.exists_pow_nat_eq ((A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0) two_pos
  set z := (A 0 0 - A 1 1 + w) / (2 * A 1 0) with hz
  let g : SpecialLinearGroup (Fin 2) ℂ := ⟨!![1, z; 0, 1], by simp⟩
  have e : g 0 0 = 1 ∧ g 0 1 = z ∧ g 1 0 = 0 ∧ g 1 1 = 1 := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨g, ?_⟩
  rw [(conj_entries g A).1, e.2.1, e.2.2.2, hz]
  field_simp
  linear_combination (-1 : ℂ) * hw

/-- Every matrix of `SL(2, ℂ)` is conjugate to a lower triangular one whose lower left entry has
absolute value at most `1`. -/
theorem exists_conj_triangular (A : SpecialLinearGroup (Fin 2) ℂ) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ,
      (g⁻¹ * A * g) 0 1 = 0 ∧ ‖(g⁻¹ * A * g) 1 0‖ ≤ 1 := by
  obtain ⟨g, hg⟩ := exists_conj_apply_zero_one_eq_zero A
  set M := g⁻¹ * A * g with hM
  set u : ℝ := (√(‖M 1 0‖ + 1))⁻¹ with hu
  have hu0 : u ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.2 (by positivity))
  let D : SpecialLinearGroup (Fin 2) ℂ :=
    ⟨!![(u : ℂ), 0; 0, (u : ℂ)⁻¹], by simp [det_fin_two_of, hu0]⟩
  refine ⟨g * D, ?_⟩
  rw [show (g * D)⁻¹ * A * (g * D) = D⁻¹ * M * D by rw [hM]; group]
  have e : D 0 0 = (u : ℂ) ∧ D 0 1 = 0 ∧ D 1 0 = 0 ∧ D 1 1 = (u : ℂ)⁻¹ :=
    ⟨rfl, rfl, rfl, rfl⟩
  rw [(conj_entries D M).1, (conj_entries D M).2.1, e.1, e.2.1, e.2.2.1, e.2.2.2, hg]
  refine ⟨by ring, ?_⟩
  rw [neg_zero, zero_mul, zero_add, mul_zero, add_zero, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_right_comm, ← abs_mul, hu, ← mul_inv,
    Real.mul_self_sqrt (by positivity), abs_inv, abs_of_pos (by positivity), ← div_eq_inv_mul,
    div_le_one (by positivity)]
  linarith

/-- The trace is unchanged by conjugation. -/
theorem trace_entries_conj (g A : SpecialLinearGroup (Fin 2) ℂ) :
    (g⁻¹ * A * g) 0 0 + (g⁻¹ * A * g) 1 1 = A 0 0 + A 1 1 := by
  have h : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  rw [(conj_entries g A).2.2.1, (conj_entries g A).2.2.2]
  linear_combination (A 0 0 + A 1 1) * h

/-- **A matrix of bounded trace moves some point by a bounded distance.** -/
theorem exists_dist_smul_le_of_norm_trace_le {A : SpecialLinearGroup (Fin 2) ℂ} {B : ℝ}
    (h : ‖A 0 0 + A 1 1‖ ≤ B) :
    ∃ p : UpperHalfSpace, dist p (A • p) ≤ (B + 1) ^ 2 + 1 := by
  obtain ⟨g, h01, h10⟩ := exists_conj_triangular A
  refine ⟨g • basePoint, ?_⟩
  set M := g⁻¹ * A * g with hM
  have htr : ‖M 0 0 + M 1 1‖ ≤ B := by rwa [hM, trace_entries_conj]
  have hdet : M 0 0 * M 1 1 = 1 := by
    have := M.det_coe
    rw [Matrix.det_fin_two, h01, zero_mul, sub_zero] at this
    exact this
  have hprod : ‖M 0 0‖ * ‖M 1 1‖ = 1 := by rw [← norm_mul, hdet, norm_one]
  have hbound : ‖M 0 0‖ ≤ B + 1 ∧ ‖M 1 1‖ ≤ B + 1 := by
    have hB : 0 ≤ B := (norm_nonneg _).trans htr
    have h0 : 0 < ‖M 0 0‖ := norm_pos_iff.2 fun h => by simp [h] at hdet
    have h1 : 0 < ‖M 1 1‖ := norm_pos_iff.2 fun h => by simp [h] at hdet
    have ha := norm_sub_norm_le (M 0 0) (-M 1 1)
    have hd := norm_sub_norm_le (M 1 1) (-M 0 0)
    rw [norm_neg, sub_neg_eq_add] at ha hd
    rw [add_comm (M 1 1) (M 0 0)] at hd
    constructor
    · rcases le_total ‖M 0 0‖ 1 with h | h
      · linarith
      · nlinarith
    · rcases le_total ‖M 1 1‖ 1 with h | h
      · linarith
      · nlinarith
  have he : dist (g • basePoint) (A • g • basePoint) = dist basePoint (M • basePoint) := by
    rw [← dist_smul g⁻¹, inv_smul_smul, hM, mul_smul, mul_smul]
  rw [he]
  have hsum := normSq_entries_eq M
  simp only [normSq_eq_norm_sq, h01, norm_zero] at hsum
  have hle := le_cosh_self (dist_nonneg (x := basePoint) (y := M • basePoint))
  nlinarith [norm_nonneg (M 0 0), norm_nonneg (M 1 1), norm_nonneg (M 1 0), hbound.1, hbound.2]

/-- Every point of hyperbolic 3-space is carried to the base point by a matrix of `SL(2, ℂ)`. -/
theorem exists_smul_eq_basePoint (p : UpperHalfSpace) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ, g • p = basePoint := by
  refine ⟨(affineMatrix ((Real.log p.t : ℝ) : ℂ) p.z)⁻¹, ?_⟩
  rw [inv_smul_eq_iff]
  refine UpperHalfSpace.ext ?_ ?_
  · simp [affineMatrix_smul_z, basePoint_z]
  · simp [affineMatrix_smul_t, basePoint_t, Real.exp_log p.t_pos]

end Hyperbolic
