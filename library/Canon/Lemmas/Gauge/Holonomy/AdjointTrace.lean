/-
The trace and the axis of the adjoint rotation of an element of `SU(2)`.
-/
import Canon.Lemmas.Gauge.Holonomy.AdjointRotation

/-!
# The trace and the axis of the adjoint rotation

For `a = c + x i + y j + z k` in `SU(2)` the adjoint matrix is the rotation of the unit quaternion
`a`: its trace is `4 c ^ 2 - 1`, it is the identity for `a = ±1`, and otherwise its fixed vectors
are the multiples of one unit vector.

* `Gauge.trace_adjointMatrix`, `Gauge.adjointMatrix_eq_one`, `Gauge.exists_adjointMatrix_axis`.
-/

namespace Gauge

open scoped Matrix Matrix.Norms.L2Operator

open Matrix (specialUnitaryGroup)
open IsReidemeisterTorsion

noncomputable section

/-- The adjoint matrix in the four real coordinates of an element of `SU(2)`. -/
theorem exists_adjointMatrix_eq (a : specialUnitaryGroup (Fin 2) ℂ) :
    ∃ c x y z : ℝ, c ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1 ∧
      (Matrix.trace (a : Matrix (Fin 2) (Fin 2) ℂ)).re = 2 * c ∧
      adjointMatrix a =
        !![c ^ 2 + x ^ 2 - y ^ 2 - z ^ 2, 2 * (x * y - c * z), 2 * (x * z + c * y);
          2 * (x * y + c * z), c ^ 2 - x ^ 2 + y ^ 2 - z ^ 2, 2 * (y * z - c * x);
          2 * (x * z - c * y), 2 * (y * z + c * x), c ^ 2 - x ^ 2 - y ^ 2 + z ^ 2] := by
  obtain ⟨hu, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.1 a.2
  generalize (a : Matrix (Fin 2) (Fin 2) ℂ) = A at hu hdet ⊢
  have hadj : star A = A.adjugate := by
    refine left_inv_eq_right_inv (Matrix.mem_unitaryGroup_iff'.1 hu) ?_
    rw [Matrix.mul_adjugate, hdet, one_smul]
  have h11 : A 1 1 = star (A 0 0) := by
    have h := congrFun (congrFun hadj 0) 0
    rw [Matrix.star_apply, Matrix.adjugate_fin_two] at h
    simpa using h.symm
  have h10 : A 1 0 = -star (A 0 1) := by
    have h := congrFun (congrFun hadj 1) 0
    rw [Matrix.star_apply, Matrix.adjugate_fin_two] at h
    simp at h
    rw [← RCLike.star_def] at h
    rw [h, neg_neg]
  refine ⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two, h11, h10] at hdet
    have := congrArg Complex.re hdet
    simp at this
    linarith
  · rw [Matrix.trace_fin_two, h11]
    simp
    ring
  · have hform : A = !![A 0 0, A 0 1; -star (A 0 1), star (A 0 0)] := by
      rw [Matrix.eta_fin_two A, h11, h10]
      simp
    generalize A 0 0 = u, A 0 1 = w at hform
    ext i j
    rw [adjointMatrix, Matrix.of_apply, traceForm_apply, hform, Matrix.trace_fin_two]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, suTwoFrame, invSqrtTwo, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] <;>
      ring_nf <;> simp only [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)] <;> ring

/-- The trace of the adjoint matrix is the square of the trace minus one. -/
theorem trace_adjointMatrix (a : specialUnitaryGroup (Fin 2) ℂ) :
    (adjointMatrix a).trace = (Matrix.trace (a : Matrix (Fin 2) (Fin 2) ℂ)).re ^ 2 - 1 := by
  obtain ⟨c, x, y, z, h1, h2, h⟩ := exists_adjointMatrix_eq a
  rw [h, h2, Matrix.trace_fin_three]
  simp
  linear_combination -h1

/-- An element of trace `±2` acts trivially. -/
theorem adjointMatrix_eq_one (a : specialUnitaryGroup (Fin 2) ℂ)
    (ha : (Matrix.trace (a : Matrix (Fin 2) (Fin 2) ℂ)).re ^ 2 = 4) : adjointMatrix a = 1 := by
  obtain ⟨c, x, y, z, h1, h2, h⟩ := exists_adjointMatrix_eq a
  rw [h2] at ha
  have hx : x = 0 := pow_eq_zero_iff (two_ne_zero) |>.1
    (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z])
  have hy : y = 0 := pow_eq_zero_iff (two_ne_zero) |>.1
    (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z])
  have hz : z = 0 := pow_eq_zero_iff (two_ne_zero) |>.1
    (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z])
  have hc : c ^ 2 = 1 := by linarith
  rw [h, hx, hy, hz]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hc]

/-- An element of trace other than `±2` fixes exactly the multiples of a unit vector. -/
theorem exists_adjointMatrix_axis (a : specialUnitaryGroup (Fin 2) ℂ)
    (ha : (Matrix.trace (a : Matrix (Fin 2) (Fin 2) ℂ)).re ^ 2 ≠ 4) :
    ∃ w : Fin 3 → ℝ, adjointMatrix a *ᵥ w = w ∧ dotProduct w w = 1 ∧
      ∀ v, adjointMatrix a *ᵥ v = v → ∃ t : ℝ, v = t • w := by
  obtain ⟨c, x, y, z, h1, h2, h⟩ := exists_adjointMatrix_eq a
  rw [h2] at ha
  have hpos : 0 < x ^ 2 + y ^ 2 + z ^ 2 := by
    rcases (add_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg y)) (sq_nonneg z)).lt_or_eq with hl | hl
    · exact hl
    · exact absurd (by linarith) ha
  set L := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) with hL
  have hL0 : 0 < L := Real.sqrt_pos.2 hpos
  have hLL : L * L = x ^ 2 + y ^ 2 + z ^ 2 := Real.mul_self_sqrt hpos.le
  refine ⟨L⁻¹ • ![x, y, z], ?_, ?_, fun v hv => ⟨L⁻¹ * (x * v 0 + y * v 1 + z * v 2), ?_⟩⟩
  · rw [Matrix.mulVec_smul, h]
    congr 1
    funext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · linear_combination x * h1
    · linear_combination y * h1
    · linear_combination z * h1
  · simp [dotProduct, Fin.sum_univ_three]
    field_simp
    linear_combination -hLL
  · rw [h] at hv
    have e0 := congrFun hv 0
    have e1 := congrFun hv 1
    have e2 := congrFun hv 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e0 e1 e2
    have n0 : y * v 2 - z * v 1 = 0 := by
      linear_combination (c / 2) * e0 - (y / 2) * e2 + (z / 2) * e1 -
        (c * v 0 / 2 + y * v 2 - z * v 1 - y * v 2 / 2 + z * v 1 / 2) * h1
    have n1 : z * v 0 - x * v 2 = 0 := by
      linear_combination (c / 2) * e1 - (z / 2) * e0 + (x / 2) * e2 -
        (c * v 1 / 2 + z * v 0 - x * v 2 - z * v 0 / 2 + x * v 2 / 2) * h1
    have n2 : x * v 1 - y * v 0 = 0 := by
      linear_combination (c / 2) * e2 - (x / 2) * e1 + (y / 2) * e0 -
        (c * v 2 / 2 + x * v 1 - y * v 0 - x * v 1 / 2 + y * v 0 / 2) * h1
    funext i
    rw [smul_smul, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp <;> field_simp
    · linear_combination v 0 * hLL - y * n2 + z * n1
    · linear_combination v 1 * hLL - z * n0 + x * n2
    · linear_combination v 2 * hLL - x * n1 + y * n0

end

end Gauge
