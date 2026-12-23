/-
The frame of the coordinates about a circle of latitude on the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeModel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.CurvatureMatrix

/-!
# The frame of the coordinates about a circle of latitude

The matrix of the frame is smooth near the circle, keeps the Kähler form, and has determinant one.
The frame of the metric which is flat near the circle is as near to an orthonormal one as we like if
the tube is thin.

## Main results

* `FurtherProofs.InstantonKnot.contDiffOn_latitudeMatrix`: the matrix is smooth.
* `FurtherProofs.InstantonKnot.latitudeMatrix_mul_mul_transpose`: it keeps the Kähler form.
* `FurtherProofs.InstantonKnot.exists_abs_frozenMatrix_sub_le`: thin tubes.
-/

open scoped ContDiff Matrix Topology
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {t η : ℝ} {y : EuclideanSpace ℝ (Fin 3)}

/-- Under the first root there is a positive number. -/
private theorem radius_pos (ht : t ∈ Icc 0 1) (hy : ‖y‖ < 1 / 8) :
    0 < 1 - latitudeScale t * (y 1 ^ 2 + y 2 ^ 2) := by
  have h := EuclideanSpace.real_norm_sq_eq y
  rw [Fin.sum_univ_three] at h
  have h1 : ‖y‖ ^ 2 < (1 / 8) ^ 2 := by gcongr
  have h2 : 0 ≤ latitudeScale t := by
    unfold latitudeScale
    nlinarith [ht.1, ht.2]
  have h3 : latitudeScale t ≤ 1 := by
    unfold latitudeScale
    nlinarith [sq_nonneg (2 * t - 1)]
  nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]

/-- Under the second root there is a positive number. -/
private theorem scale_pos (ht : t ∈ Icc 0 1) (hy : ‖y‖ < 1 / 8) :
    0 < (1 - 4 * (1 - t) * y 0) * (1 + 4 * t * y 0 - 4 * t * (y 1 ^ 2 + y 2 ^ 2)) := by
  have h := EuclideanSpace.real_norm_sq_eq y
  rw [Fin.sum_univ_three] at h
  have h1 : ‖y‖ ^ 2 < (1 / 8) ^ 2 := by gcongr
  have h2 : |y 0| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y 0
  obtain ⟨h3, h4⟩ := abs_le.1 h2
  obtain ⟨h5, h6⟩ := ht
  apply mul_pos
  · nlinarith
  · nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]

/-- On the circle the frame is orthonormal. -/
theorem latitudeMatrix_zero (t : ℝ) : latitudeMatrix t 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [latitudeMatrix]

/-- The matrix is smooth where there are positive numbers under the roots. -/
private theorem contDiffAt_latitudeMatrix
    (h1 : 0 < 1 - latitudeScale t * (y 1 ^ 2 + y 2 ^ 2))
    (h2 : 0 < (1 - 4 * (1 - t) * y 0) * (1 + 4 * t * y 0 - 4 * t * (y 1 ^ 2 + y 2 ^ 2)))
    (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => latitudeMatrix z.1 z.2 i j) (t, y) := by
  have hl : ContDiff ℝ ∞ latitudeScale := by
    unfold latitudeScale
    fun_prop
  have hr : ContDiffAt ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
      √(1 - latitudeScale z.1 * (z.2 1 ^ 2 + z.2 2 ^ 2))) (t, y) :=
    ContDiffAt.sqrt (by fun_prop) h1.ne'
  have hs : ContDiffAt ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
      √((1 - 4 * (1 - z.1) * z.2 0) * (1 + 4 * z.1 * z.2 0 - 4 * z.1 * (z.2 1 ^ 2 + z.2 2 ^ 2))))
      (t, y) :=
    ContDiffAt.sqrt (by fun_prop) h2.ne'
  have h3 := (Real.sqrt_pos.2 h1).ne'
  have h4 := (Real.sqrt_pos.2 h2).ne'
  fin_cases i <;> fin_cases j <;> simp [latitudeMatrix] <;> fun_prop (disch := simp [h3, h4])

/-- The frame depends smoothly on the circle and the place. -/
theorem contDiffOn_latitudeMatrix (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => latitudeMatrix z.1 z.2 i j)
      {z | z.1 ∈ Icc 0 1 ∧ ‖z.2‖ < 1 / 8} :=
  fun _ hz => (contDiffAt_latitudeMatrix (radius_pos hz.1 hz.2) (scale_pos hz.1 hz.2) i
    j).contDiffWithinAt

/-- The shape of the matrix. -/
private theorem exists_latitudeMatrix_eq (ht : t ∈ Icc 0 1) (hy : ‖y‖ < 1 / 8) :
    ∃ s r a l u v : ℝ, s ≠ 0 ∧ r ≠ 0 ∧ r ^ 2 = 1 - l * (u ^ 2 + v ^ 2) ∧ latitudeMatrix t y =
      !![s, 0, -2 * r * a * v, 2 * r * a * u;
        0, 1 / s, 0, 0;
        0, -2 * a * u / s, r + l * u ^ 2 / r, l * u * v / r;
        0, -2 * a * v / s, l * u * v / r, r + l * v ^ 2 / r] :=
  have h := Real.sqrt_pos.2 (radius_pos ht hy)
  ⟨_, _, _, _, _, _, (div_pos (Real.sqrt_pos.2 (scale_pos ht hy)) h).ne', h.ne',
    Real.sq_sqrt (radius_pos ht hy).le, rfl⟩

/-- The coordinates make the Kähler form constant. -/
theorem latitudeMatrix_mul_mul_transpose (ht : t ∈ Icc 0 1) (hy : ‖y‖ < 1 / 8) :
    latitudeMatrix t y * kaehlerMatrix.map (Int.cast : ℤ → ℝ) * (latitudeMatrix t y)ᵀ =
      kaehlerMatrix.map (Int.cast : ℤ → ℝ) := by
  obtain ⟨s, r, a, l, u, v, hs, hr, h, h'⟩ := exists_latitudeMatrix_eq ht hy
  rw [h']
  clear h'
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.map_apply]
  fin_cases i <;> fin_cases j <;> simp [kaehlerMatrix] <;> field_simp <;> grind

/-- The coordinates keep the volume. -/
theorem det_latitudeMatrix (ht : t ∈ Icc 0 1) (hy : ‖y‖ < 1 / 8) :
    (latitudeMatrix t y).det = 1 := by
  obtain ⟨s, r, a, l, u, v, hs, hr, h, h'⟩ := exists_latitudeMatrix_eq ht hy
  simp only [h', Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [Fin.succAbove]
  field_simp
  linear_combination r ^ 2 * h

/-- In a thin tube the flattened frame is as near to an orthonormal one as we like. -/
theorem exists_abs_frozenMatrix_sub_le (hη : 0 < η) : ∃ R₀ ∈ Ioc 0 (1 / 32), ∀ R ∈ Ioo 0 R₀,
    ∀ t ∈ Icc 0 1, ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ ≤ 4 * R → ∀ i j,
      |frozenMatrix t R y i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ η := by
  have h1 (t : ℝ) : ContinuousAt (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => latitudeMatrix z.1 z.2)
      (t, 0) :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
      (contDiffAt_latitudeMatrix (by simp) (by simp) i j).continuousAt
  have h2 (t : ℝ) : ContinuousAt
      (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => (latitudeMatrix z.1 z.2)⁻¹) (t, 0) := by
    refine (continuousAt_matrix_inv 1 ?_).comp_of_eq (h1 t) (latitudeMatrix_zero t)
    rw [Matrix.det_one]
    exact NormedRing.inverse_continuousAt 1
  have h3 : ∀ᶠ z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) in 𝓝 (0, 0),
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, |((latitudeMatrix t z.1)⁻¹ * latitudeMatrix t z.2) i j -
        (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| < η := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    have h4 := (h2 t).comp_of_eq (f := fun z : (EuclideanSpace ℝ (Fin 3) ×
      EuclideanSpace ℝ (Fin 3)) × ℝ => (z.2, z.1.1)) (x := ((0, 0), t)) (by fun_prop) rfl
    have h5 := (h1 t).comp_of_eq (f := fun z : (EuclideanSpace ℝ (Fin 3) ×
      EuclideanSpace ℝ (Fin 3)) × ℝ => (z.2, z.1.2)) (x := ((0, 0), t)) (by fun_prop) rfl
    have h6 := ((continuous_id.matrix_elem i j).continuousAt.comp (h4.mul h5)).sub
      (continuousAt_const (y := (1 : Matrix (Fin 4) (Fin 4) ℝ) i j))
    exact h6.abs.eventually_lt continuousAt_const (by simpa [latitudeMatrix_zero] using hη)
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h3
  refine ⟨min (1 / 32) (ε / 4), ⟨by positivity, min_le_left _ _⟩, fun R hR t ht y hy i j => ?_⟩
  refine (h (y := (_, y)) ?_ t ht i j).le
  have h4 : ‖y‖ < ε := by
    have := hR.2.trans_le (min_le_right _ _)
    linarith
  rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
  refine max_lt ?_ h4
  rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg y) (Real.smoothTransition.le_one _)).trans_lt h4

end FurtherProofs.InstantonKnot
