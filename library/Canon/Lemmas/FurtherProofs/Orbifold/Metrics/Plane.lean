/-
Matrices which act in the plane of the time and of one direction in the slice.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Line

/-!
# Matrices which act in a plane

The metrics near a place where two hypersurfaces cross are given by matrices which act in the plane
of the time and of one direction in the slice.

## Main definitions

* `FurtherProofs.Orbifold.planeMatrix w M`: the matrix `M` in the plane of the time and of `w`.
* `FurtherProofs.Orbifold.turnMatrix s`: turns between two hypersurfaces.

## Main results

* `FurtherProofs.Orbifold.isStraight_planeMatrix`: positive determinant and trace.
* `FurtherProofs.Orbifold.isStraight_single_mul`: the times may run faster or slower, and the
  metric may be nearer to the given one.
-/

open Set

noncomputable section

namespace FurtherProofs.Orbifold

variable {n : ℕ}

/-- The time and the vector `w` of the slice. -/
private def planeColumns (w : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin 2) ℝ :=
  .of fun i => ![(Pi.single 0 1 : Fin (n + 1) → ℝ) i, (Fin.cons 0 w : Fin (n + 1) → ℝ) i]

/-- The coordinates in the plane of the time and of `w`. -/
private def planeRows (w : Fin n → ℝ) : Matrix (Fin 2) (Fin (n + 1)) ℝ :=
  .of ![Pi.single 0 1, (w ⬝ᵥ w)⁻¹ • (Fin.cons 0 w : Fin (n + 1) → ℝ)]

/-- The matrix `M` acts in the plane of the time and of the vector `w` of the slice.  In the
directions at right angles to the plane nothing changes. -/
def planeMatrix (w : Fin n → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  1 + planeColumns w * (M - 1) * planeRows w

variable {w : Fin n → ℝ}

private theorem planeRows_mul_planeColumns (hw : w ≠ 0) : planeRows w * planeColumns w = 1 := by
  have h : w ⬝ᵥ w ≠ 0 := mt dotProduct_self_eq_zero.1 hw
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [planeRows, planeColumns, Matrix.mul_apply, Fin.sum_univ_succ, mul_assoc, ← Finset.mul_sum]
  exact inv_mul_cancel₀ h

variable (M M' : Matrix (Fin 2) (Fin 2) ℝ)

theorem planeMatrix_one : planeMatrix w 1 = 1 := by simp [planeMatrix]

theorem planeMatrix_mul (hw : w ≠ 0) :
    planeMatrix w (M * M') = planeMatrix w M * planeMatrix w M' := by
  have h : planeColumns w * (M - 1) * planeRows w * (planeColumns w * (M' - 1) * planeRows w) =
      planeColumns w * ((M - 1) * (M' - 1)) * planeRows w := by
    rw [Matrix.mul_assoc _ (planeRows w), ← Matrix.mul_assoc (planeRows w),
      ← Matrix.mul_assoc (planeRows w), planeRows_mul_planeColumns hw, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have h' : M * M' - 1 = M' - 1 + (M - 1) + (M - 1) * (M' - 1) := by noncomm_ring
  rw [planeMatrix, planeMatrix, planeMatrix, add_mul, mul_add, mul_add, h, one_mul, one_mul,
    mul_one, add_assoc, h', Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    add_assoc]

theorem det_planeMatrix (hw : w ≠ 0) : (planeMatrix w M).det = M.det := by
  rw [planeMatrix, Matrix.det_one_add_mul_comm, ← Matrix.mul_assoc, planeRows_mul_planeColumns hw,
    Matrix.one_mul, add_sub_cancel]

/-- Half of a turn of the metric between two hypersurfaces which cross: for `s = 0` nothing changes,
and for `s = 1` it is a quarter turn. -/
def turnMatrix (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 - s ^ 2, -(s * (2 - s ^ 2)); s, 1 - s ^ 2]

theorem det_turnMatrix (s : ℝ) : (turnMatrix s).det = 1 := by
  rw [turnMatrix, Matrix.det_fin_two_of]
  ring

/-- Segments which begin at the identity. -/
theorem line_planeMatrix (c : ℝ) :
    (1 - c) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) + c • planeMatrix w M =
      planeMatrix w ((1 - c) • 1 + c • M) := by
  have h : (1 - c) • 1 + c • M - 1 = c • (M - 1) := by module
  rw [planeMatrix, planeMatrix, h, Matrix.mul_smul, Matrix.smul_mul]
  module

/-- A change of the speed and of the beginning of the times. -/
theorem planeMatrix_lower (c b : ℝ) : planeMatrix w !![c, 0; b, 1] =
    1 + Matrix.vecMulVec (Fin.cons (c - 1) (b • w)) (Pi.single 0 1) := by
  rw [planeMatrix]
  congr 1
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i <;>
    simp [planeRows, planeColumns, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two,
      mul_comm]

/-- A change of the speed of the times. -/
theorem planeMatrix_speed (c : ℝ) :
    planeMatrix w !![c, 0; 0, 1] = 1 + (c - 1) • Matrix.single 0 0 1 := by
  rw [planeMatrix_lower, zero_smul]
  congr 1
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
    simp [Matrix.vecMulVec_apply, (Fin.succ_ne_zero _).symm]

/-- A change of the direction of the times. -/
theorem planeMatrix_upper (b : ℝ) : planeMatrix w !![1, b; 0, 1] =
    1 + (b / (w ⬝ᵥ w)) • Matrix.vecMulVec (Pi.single 0 1) (Fin.cons 0 w) := by
  rw [planeMatrix]
  congr 1
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i <;>
    simp [planeRows, planeColumns, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two,
      div_eq_mul_inv, mul_assoc]

/-- **Half a turn** in the plane. -/
theorem planeMatrix_neg_one : planeMatrix w (-1) = 1 - (2 : ℝ) •
    (Matrix.vecMulVec (Pi.single 0 1) (Pi.single 0 1) +
      (w ⬝ᵥ w)⁻¹ • Matrix.vecMulVec (Fin.cons 0 w) (Fin.cons 0 w)) := by
  rw [planeMatrix, sub_eq_add_neg]
  congr 1
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
    simp [planeRows, planeColumns, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two] <;>
    ring

variable {M}

private theorem det_line_pos (h : 0 < M.det) (h' : 0 ≤ M.trace) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    0 < ((1 - c) • 1 + c • M).det := by
  have h1 : ((1 - c) • 1 + c • M).det = (1 - c) ^ 2 + c * (1 - c) * M.trace + c ^ 2 * M.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
    simp
    ring
  rw [h1]
  rcases hc.2.eq_or_lt with rfl | h2
  · simpa using h
  · have := sub_pos.2 h2
    have := hc.1
    positivity

/-- **Straight matrices**: those of positive determinant and non-negative trace. -/
theorem isStraight_planeMatrix (hw : w ≠ 0) (h : 0 < M.det) (h' : 0 ≤ M.trace) :
    IsStraight (planeMatrix w M) := fun c hc => by
  rw [line_planeMatrix, det_planeMatrix _ hw]
  exact det_line_pos h h' hc

/-- **Matrices which stay straight** if the times run faster or slower, and if the metric is nearer
to the given one. -/
theorem isStraight_single_mul (hw : w ≠ 0) (h : 0 < M.det) (h0 : 0 ≤ M 0 0) (h1 : 0 ≤ M 1 1) {c : ℝ}
    (hc : 0 < c) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : IsStraight
      ((1 + (c - 1) • Matrix.single 0 0 1) * ((1 - t) • 1 + t • planeMatrix w M)) := by
  have h2 := det_line_pos h (by rw [Matrix.trace_fin_two]; exact add_nonneg h0 h1) ht
  rw [line_planeMatrix, ← planeMatrix_speed (w := w), ← planeMatrix_mul _ _ hw]
  refine isStraight_planeMatrix hw ?_ ?_
  · rw [Matrix.det_mul, Matrix.det_fin_two_of]
    simpa using mul_pos hc h2
  · rw [Matrix.trace_fin_two]
    have := ht.1
    have := sub_nonneg.2 ht.2
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply]
    simp
    positivity

end FurtherProofs.Orbifold
