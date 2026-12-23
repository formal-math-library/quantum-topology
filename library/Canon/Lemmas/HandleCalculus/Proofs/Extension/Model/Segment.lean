/-
The segments from the hole of a handle step to the unit circle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Model.Config
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Segments from the hole

Along the line from the hole `(1/2, 0)` with unit direction `e` the function of the configuration
is `((s - mid e)² - half e²) * q (s, e)`, where `mid e ± half e` are the abscissae at the hole and
at the unit circle, and `q` is positive for directions outside a wedge about the one to the left.

## Main definitions

* `HandleCalculus.segHalf`, `HandleCalculus.segMid`, `HandleCalculus.segFactor`: the two numbers
  and the factor.
* `HandleCalculus.segDir`: the directions, by the tangent of half the angle.

## Main results

* `HandleCalculus.stepFun_segment`, `HandleCalculus.segFactor_pos`
-/

open Set Manifold.SpunDomain
open scoped ContDiff

noncomputable section

namespace HandleCalculus

/-- Half the distance between the two intersections with the unit circle of a line through
`(1/2, 0)`. -/
def segRoot (e : Plane) : ℝ :=
  Real.sqrt (1 - e 1 ^ 2 / 4)

variable (m : ℕ)

/-- Half the length of a segment. -/
def segHalf (e : Plane) : ℝ :=
  (-e 0 / 2 + segRoot e - stepRadius m) / 2

/-- The middle of a segment. -/
def segMid (e : Plane) : ℝ :=
  (-e 0 / 2 + segRoot e + stepRadius m) / 2

/-- The factor of the function of the configuration without zeros on the segments. -/
def segFactor (z : ℝ × Plane) : ℝ :=
  (z.1 + stepRadius m) * (z.1 - (-z.2 0 / 2 - segRoot z.2)) *
    ∏ i ∈ Finset.univ.erase 0,
      (‖stepCentre m 0 + z.1 • z.2 - stepCentre m i‖ ^ 2 - stepRadius m ^ 2)

/-- The direction with given tangent of half the angle. -/
def segDir (u : ℝ) : Plane :=
  !₂[(1 - u ^ 2) / (1 + u ^ 2), 2 * u / (1 + u ^ 2)]

variable {m}

/-- The squared distance from the hole. -/
theorem norm_sub_stepCentre_zero_sq (p : Plane) :
    ‖p - stepCentre m 0‖ ^ 2 = (p 0 - 1 / 2) ^ 2 + p 1 ^ 2 := by
  rw [plane_norm_sq, stepCentre_zero]
  simp

/-- The other holes are not met by the segments. -/
theorem lt_norm_sub_of_cone {p : Plane}
    (hp : -(29 / 40) * ‖p - stepCentre m 0‖ < p 0 - 1 / 2) {i : Fin (m + 1)} (hi : i ≠ 0) :
    stepRadius m < ‖p - stepCentre m i‖ := by
  by_contra h
  obtain ⟨h0, h1⟩ := stepCentre_bound hi
  have hr := stepRadius_pos m
  have hr' := stepRadius_le m
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 h) 2
  rw [plane_norm_sq] at h2
  simp only [PiLp.sub_apply] at h2
  have hsq0 : (p 0 - stepCentre m i 0) ^ 2 ≤ stepRadius m ^ 2 := by
    nlinarith [sq_nonneg (p 1 - stepCentre m i 1)]
  have hsq1 : (p 1 - stepCentre m i 1) ^ 2 ≤ stepRadius m ^ 2 := by
    nlinarith [sq_nonneg (p 0 - stepCentre m i 0)]
  obtain ⟨h5, h6⟩ := abs_le.1 (abs_le_of_sq_le_sq hsq0 hr.le)
  obtain ⟨h7, h8⟩ := abs_le.1 (abs_le_of_sq_le_sq hsq1 hr.le)
  obtain ⟨h9, h10⟩ := abs_le.1 h1
  have hn := norm_sub_stepCentre_zero_sq (m := m) p
  have hneg : p 0 - 1 / 2 ≤ -(499 / 1000) := by linarith
  have hy : p 1 ^ 2 ≤ (101 / 1000) ^ 2 := by nlinarith
  have hsq := pow_lt_pow_left₀
    (show -(p 0 - 1 / 2) < 29 / 40 * ‖p - stepCentre m 0‖ by linarith) (by linarith) two_ne_zero
  nlinarith

variable {e : Plane}

/-- Bounds for a unit direction. -/
theorem segRoot_bounds (he : ‖e‖ = 1) :
    4 / 5 < segRoot e ∧ segRoot e ^ 2 = 1 - e 1 ^ 2 / 4 ∧ |e 0| ≤ 1 := by
  have h1 : e 0 ^ 2 + e 1 ^ 2 = 1 := by rw [← plane_norm_sq, he, one_pow]
  exact ⟨Real.lt_sqrt_of_sq_lt (by nlinarith [sq_nonneg (e 0)]),
    Real.sq_sqrt (by nlinarith [sq_nonneg (e 0)]),
    abs_le_one_iff_mul_self_le_one.2 (by nlinarith)⟩

/-- The segments are not degenerate. -/
theorem segHalf_pos (he : ‖e‖ = 1) : 0 < segHalf m e := by
  obtain ⟨h1, -, h2⟩ := segRoot_bounds he
  have := stepRadius_le m
  simp only [segHalf]
  linarith [abs_le.1 h2]

/-- The factor is positive on the segments. -/
theorem segFactor_pos (he : ‖e‖ = 1) (he0 : -(29 / 40) < e 0) {s : ℝ} (hs : 0 < s) :
    0 < segFactor m (s, e) := by
  obtain ⟨h1, -, h2⟩ := segRoot_bounds he
  refine mul_pos (mul_pos (add_pos hs (stepRadius_pos m)) (by linarith [abs_le.1 h2]))
    (Finset.prod_pos fun i hi => sub_pos.2 (pow_lt_pow_left₀
      (lt_norm_sub_of_cone ?_ (Finset.ne_of_mem_erase hi)) (stepRadius_pos m).le two_ne_zero))
  rw [add_sub_cancel_left, norm_smul, he, Real.norm_of_nonneg hs.le, mul_one, stepCentre_zero]
  simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
  nlinarith

/-- **The function of the configuration along a segment.** -/
theorem stepFun_segment (he : ‖e‖ = 1) (s : ℝ) :
    stepFun m (stepCentre m 0 + s • e) =
      ((s - segMid m e) ^ 2 - segHalf m e ^ 2) * segFactor m (s, e) := by
  obtain ⟨-, hrt, -⟩ := segRoot_bounds he
  have h1 : e 0 ^ 2 + e 1 ^ 2 = 1 := by rw [← plane_norm_sq, he, one_pow]
  have h2 : ‖stepCentre m 0 + s • e‖ ^ 2 - 1 =
      (s - (-e 0 / 2 + segRoot e)) * (s - (-e 0 / 2 - segRoot e)) := by
    rw [plane_norm_sq, stepCentre_zero]
    simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul]
    linear_combination s ^ 2 * h1 + hrt - (1 / 4 : ℝ) * h1
  have h3 : ‖stepCentre m 0 + s • e - stepCentre m 0‖ ^ 2 - stepRadius m ^ 2 =
      (s - stepRadius m) * (s + stepRadius m) := by
    rw [add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  simp only [stepFun, roundFun, h2,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1))), h3]
  simp only [segFactor, segHalf, segMid]
  ring

/-- The directions are unit vectors. -/
theorem norm_segDir (u : ℝ) : ‖segDir u‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [plane_norm_sq]
  simp only [segDir, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- The directions of small tangent are not too far to the left. -/
theorem lt_segDir_zero {u : ℝ} (hu : |u| < 5 / 2) : -(21 / 29) < segDir u 0 := by
  simp only [segDir, Matrix.cons_val_zero]
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [sq_abs u, abs_nonneg u]

/-- The tangent of half the angle gives back the direction. -/
theorem segDir_div (he : ‖e‖ = 1) (he0 : -1 < e 0) : segDir (e 1 / (1 + e 0)) = e := by
  have h2 : e 0 ^ 2 + e 1 ^ 2 = 1 := by rw [← plane_norm_sq, he, one_pow]
  have hpos : 1 + e 0 ≠ 0 := by linarith
  have h4 : 1 + (e 1 / (1 + e 0)) ^ 2 = 2 / (1 + e 0) := by
    field_simp
    linear_combination h2
  ext i
  fin_cases i
  · show (1 - (e 1 / (1 + e 0)) ^ 2) / (1 + (e 1 / (1 + e 0)) ^ 2) = e 0
    rw [h4, show 1 - (e 1 / (1 + e 0)) ^ 2 = 2 - 2 / (1 + e 0) by linarith [h4]]
    field_simp
    ring
  · show 2 * (e 1 / (1 + e 0)) / (1 + (e 1 / (1 + e 0)) ^ 2) = e 1
    rw [h4]
    field_simp

/-- The direction gives back the tangent of half the angle. -/
theorem div_segDir (u : ℝ) : segDir u 1 / (1 + segDir u 0) = u := by
  simp only [segDir, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- Opposite tangents give reflected directions. -/
theorem segDir_neg (u : ℝ) : segDir (-u) = flipY (segDir u) := by
  ext i
  fin_cases i <;> simp [segDir, flipY_apply, neg_div]

/-- Reflected directions give segments of the same length. -/
theorem segHalf_flipY (e : Plane) : segHalf m (flipY e) = segHalf m e := by
  simp [segHalf, segRoot, flipY_apply]

/-- Reflected directions give segments with the same middle. -/
theorem segMid_flipY (e : Plane) : segMid m (flipY e) = segMid m e := by
  simp [segMid, segRoot, flipY_apply]

/-- The hole is symmetric. -/
theorem flipY_stepCentre_zero : flipY (stepCentre m 0) = stepCentre m 0 := by
  rw [stepCentre_zero]
  ext i
  fin_cases i <;> simp [flipY_apply]

/-- The factor is symmetric. -/
theorem segFactor_flipY (s : ℝ) (e : Plane) :
    segFactor m (s, flipY e) = segFactor m (s, e) := by
  have h1 : ∏ i ∈ Finset.univ.erase 0,
      (‖stepCentre m 0 + s • flipY e - stepCentre m i‖ ^ 2 - stepRadius m ^ 2) =
      ∏ i ∈ Finset.univ.erase 0,
      (‖stepCentre m 0 + s • e - stepCentre m i‖ ^ 2 - stepRadius m ^ 2) := by
    refine (Finset.prod_equiv (stepPermY m) (fun i => ?_) fun i _ => ?_).symm
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact not_congr (stepPermY_eq_zero m i).symm
    · rw [stepCentre_permY, ← flipY_stepCentre_zero, ← map_smul, ← map_add, ← map_sub,
        LinearIsometryEquiv.norm_map, flipY_stepCentre_zero]
  simp only [segFactor, h1]
  simp [segRoot, flipY_apply]

/-- The root is smooth near unit directions. -/
theorem contDiffAt_segRoot (he : ‖e‖ = 1) : ContDiffAt ℝ ∞ segRoot e := by
  refine (contDiffAt_const.sub
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.pow 2).div_const 4)).sqrt ?_
  obtain ⟨h1, h2, -⟩ := segRoot_bounds he
  show 1 - e 1 ^ 2 / 4 ≠ 0
  rw [← h2]
  positivity

/-- Half the length is smooth near unit directions. -/
theorem contDiffAt_segHalf (he : ‖e‖ = 1) : ContDiffAt ℝ ∞ (segHalf m) e :=
  ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.neg).div_const 2).add
    (contDiffAt_segRoot he) |>.sub contDiffAt_const).div_const 2

/-- The middle is smooth near unit directions. -/
theorem contDiffAt_segMid (he : ‖e‖ = 1) : ContDiffAt ℝ ∞ (segMid m) e :=
  ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.neg).div_const 2).add
    (contDiffAt_segRoot he) |>.add contDiffAt_const).div_const 2

/-- The factor is smooth near unit directions. -/
theorem contDiffAt_segFactor (he : ‖e‖ = 1) (s : ℝ) :
    ContDiffAt ℝ ∞ (segFactor m) (s, e) := by
  have h0 : ContDiffAt ℝ ∞ (fun z : ℝ × Plane => z.2 0) (s, e) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp _ contDiffAt_snd
  have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × Plane => segRoot z.2) (s, e) :=
    ContDiffAt.comp (g := segRoot) (f := Prod.snd) (s, e) (contDiffAt_segRoot he) contDiffAt_snd
  exact ((contDiffAt_fst.add contDiffAt_const).mul
    (contDiffAt_fst.sub ((h0.neg.div_const 2).sub h1))).mul
      (contDiffAt_prod fun i _ => (((contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_snd)).sub
        contDiffAt_const).norm_sq ℝ).sub contDiffAt_const)

/-- The directions depend smoothly on the tangent. -/
theorem contDiff_segDir : ContDiff ℝ ∞ segDir := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (contDiff_const.sub (contDiff_id.pow 2)).div (contDiff_const.add (contDiff_id.pow 2))
      fun u => by positivity
  · exact (contDiff_const.mul contDiff_id).div (contDiff_const.add (contDiff_id.pow 2))
      fun u => by positivity

end HandleCalculus
