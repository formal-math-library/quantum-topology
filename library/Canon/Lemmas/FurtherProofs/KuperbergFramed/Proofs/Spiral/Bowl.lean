/-
Coordinates of three-space in which the lower half of a shell about the origin is a solid cylinder.
-/
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.DiscTwist

/-!
# Nested bowls about the origin

The paraboloids `y₂ = |(y₀, y₁)|² / c - c` with `c > 0` fill three-space without a ray. In the
coordinates of this family the lower half space is a solid cylinder, and the circles about the
origin of the plane are its parallels.

## Main results

* `FurtherProofs.KuperbergFramed.bowl`: the coordinates.
* `FurtherProofs.KuperbergFramed.injective_bowl`,
  `FurtherProofs.KuperbergFramed.det_fderiv_bowl_pos`: they are coordinates of an open set and
  preserve the orientation.
* `FurtherProofs.KuperbergFramed.bowlSize`, `FurtherProofs.KuperbergFramed.norm_bowl_le`: the
  size of the bowls.
-/

open Set Filter Module Manifold Manifold3.KKT
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The point of the bowl of size `r exp (-x₂)` over the multiple of `(x₀, x₁)`. -/
def bowl (r : ℝ) (x : VecThree) : VecThree :=
  (r * Real.exp (-x 2)) • !₂[x 0, x 1, x 0 ^ 2 + x 1 ^ 2 - 1]

variable {r : ℝ} {x : VecThree}

/-- The coordinates of the point. -/
theorem bowl_apply (r : ℝ) (x : VecThree) :
    bowl r x = !₂[r * Real.exp (-x 2) * x 0, r * Real.exp (-x 2) * x 1,
      r * Real.exp (-x 2) * (x 0 ^ 2 + x 1 ^ 2 - 1)] := by
  ext i
  fin_cases i <;> simp [bowl]

/-- The square of the distance from the axis. -/
theorem norm_planeCoord_sq (x : VecThree) : ‖planeCoord x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, planeCoord_apply]
  ring

/-- The third coordinate of the point. -/
theorem bowl_apply_two (r : ℝ) (x : VecThree) :
    bowl r x 2 = r * Real.exp (-x 2) * (‖planeCoord x‖ ^ 2 - 1) := by
  simp [bowl_apply, norm_planeCoord_sq]

/-- The map is smooth. -/
theorem contDiff_bowl (r : ℝ) : ContDiff ℝ ∞ (bowl r) := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : VecThree => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have h0 := h 0
  have h1 := h 1
  have h2 := (h 2).neg.exp
  refine ContDiff.smul (contDiff_const.mul h2) (contDiff_euclidean.2 fun i => ?_)
  fin_cases i
  exacts [h0, h1, ((h0.pow 2).add (h1.pow 2)).sub contDiff_const]

/-- **The map is injective.** -/
theorem injective_bowl (hr : 0 < r) : Function.Injective (bowl r) := by
  intro x y h
  set c := r * Real.exp (-x 2) with hc
  set d := r * Real.exp (-y 2) with hd
  have hc0 : 0 < c := by positivity
  have hd0 : 0 < d := by positivity
  have e : ∀ i, bowl r x i = bowl r y i := fun i => by rw [h]
  have e0 : c * x 0 = d * y 0 := by simpa [bowl_apply] using e 0
  have e1 : c * x 1 = d * y 1 := by simpa [bowl_apply] using e 1
  have e2 : c * (x 0 ^ 2 + x 1 ^ 2 - 1) = d * (y 0 ^ 2 + y 1 ^ 2 - 1) := by
    simpa [bowl_apply] using e 2
  have hcd : c = d := by
    have h1 : (c - d) * (c * d + (c * x 0) ^ 2 + (c * x 1) ^ 2) = 0 := by
      have h2 : c * d * (c * (x 0 ^ 2 + x 1 ^ 2 - 1)) = c * d * (d * (y 0 ^ 2 + y 1 ^ 2 - 1)) := by
        rw [e2]
      have h3 : (c * x 0) ^ 2 = (d * y 0) ^ 2 := by rw [e0]
      have h4 : (c * x 1) ^ 2 = (d * y 1) ^ 2 := by rw [e1]
      linear_combination -h2 + c * h3 + c * h4
    rcases mul_eq_zero.1 h1 with h2 | h2
    · linarith
    · have : 0 < c * d + (c * x 0) ^ 2 + (c * x 1) ^ 2 := by positivity
      linarith
  rw [hcd] at e0 e1
  have h2 : x 2 = y 2 := by
    have h3 : Real.exp (-x 2) = Real.exp (-y 2) := mul_left_cancel₀ hr.ne' hcd
    linarith [Real.exp_injective h3]
  ext i
  fin_cases i
  exacts [mul_left_cancel₀ hd0.ne' e0, mul_left_cancel₀ hd0.ne' e1, h2]

/-- The derivative of the map. -/
def bowlSlope (r : ℝ) (x : VecThree) : VecThree →L[ℝ] VecThree :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (r * Real.exp (-x 2)) • !₂[v 0 - v 2 * x 0, v 1 - v 2 * x 1,
        2 * x 0 * v 0 + 2 * x 1 * v 1 - v 2 * (x 0 ^ 2 + x 1 ^ 2 - 1)]
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by
        ext i
        fin_cases i <;> simp <;> ring }

/-- Its value. -/
theorem bowlSlope_apply (r : ℝ) (x v : VecThree) :
    bowlSlope r x v = (r * Real.exp (-x 2)) • !₂[v 0 - v 2 * x 0, v 1 - v 2 * x 1,
      2 * x 0 * v 0 + 2 * x 1 * v 1 - v 2 * (x 0 ^ 2 + x 1 ^ 2 - 1)] := rfl

/-- Its determinant. -/
theorem det_bowlSlope (r : ℝ) (x : VecThree) :
    (bowlSlope r x).det = (r * Real.exp (-x 2)) ^ 3 * (1 + x 0 ^ 2 + x 1 ^ 2) := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, bowlSlope_apply]
  ring

/-- **The derivative.** -/
theorem hasFDerivAt_bowl (r : ℝ) (x : VecThree) : HasFDerivAt (bowl r) (bowlSlope r x) x := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun y : VecThree => y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i : VecThree →L[ℝ] ℝ) x := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have he := ((hp 2).neg.exp.const_mul r)
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · refine ((he.mul (hp 0)).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [bowl_apply])
    simp [bowlSlope_apply]
    ring
  · refine ((he.mul (hp 1)).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [bowl_apply])
    simp [bowlSlope_apply]
    ring
  · refine ((he.mul ((((hp 0).pow 2).add ((hp 1).pow 2)).sub_const 1)).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [bowl_apply])
    simp [bowlSlope_apply]
    ring

/-- **The map preserves the orientation.** -/
theorem det_fderiv_bowl_pos (hr : 0 < r) (x : VecThree) : 0 < (fderiv ℝ (bowl r) x).det := by
  rw [(hasFDerivAt_bowl r x).fderiv, det_bowlSlope]
  positivity

/-- **The size of the bowls.** -/
theorem norm_bowl_le (hr : 0 < r) (hx : ‖planeCoord x‖ ≤ 1) :
    ‖bowl r x‖ ≤ r * Real.exp (-x 2) := by
  have h1 : ‖(!₂[x 0, x 1, x 0 ^ 2 + x 1 ^ 2 - 1] : VecThree)‖ ≤ 1 := by
    have h2 : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
      rw [← norm_planeCoord_sq]
      nlinarith [norm_nonneg (planeCoord x)]
    have h3 : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
    refine (abs_le_of_sq_le_sq' ?_ zero_le_one).2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
    nlinarith
  rw [bowl, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) h1

/-- The size of the bowl through a point of the lower half space; points of the upper half space are
reflected. -/
def bowlSize (y : VecThree) : ℝ := (|y 2| + √(y 2 ^ 2 + 4 * (y 0 ^ 2 + y 1 ^ 2))) / 2

/-- The size depends continuously on the point. -/
theorem continuous_bowlSize : Continuous bowlSize := by
  unfold bowlSize
  fun_prop

/-- The size of the bowl over a multiple of a point of the disc. -/
theorem bowlSize_bowl (hr : 0 < r) (hx : ‖planeCoord x‖ ≤ 1) :
    bowlSize (bowl r x) = r * Real.exp (-x 2) := by
  have h1 : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
    rw [← norm_planeCoord_sq]
    nlinarith [norm_nonneg (planeCoord x)]
  have h2 : 0 < r * Real.exp (-x 2) := by positivity
  set c := r * Real.exp (-x 2) with hc
  have h3 : √((c * (x 0 ^ 2 + x 1 ^ 2 - 1)) ^ 2 + 4 * ((c * x 0) ^ 2 + (c * x 1) ^ 2)) =
      c * (x 0 ^ 2 + x 1 ^ 2 + 1) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    ring
  have h4 : |c * (x 0 ^ 2 + x 1 ^ 2 - 1)| = c * (1 - (x 0 ^ 2 + x 1 ^ 2)) := by
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h2.le (by linarith))]
    ring
  rw [bowlSize, bowl_apply, ← hc]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h3, h4]
  ring

/-- A point is not far from the origin compared with the size of its bowl. -/
theorem norm_le_bowlSize (y : VecThree) : ‖y‖ ≤ 3 / 2 * bowlSize y := by
  have h1 : |y 2| ≤ √(y 2 ^ 2 + 4 * (y 0 ^ 2 + y 1 ^ 2)) := by
    refine Real.abs_le_sqrt ?_
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have h2 : √(y 2 ^ 2 + 4 * (y 0 ^ 2 + y 1 ^ 2)) ^ 2 = y 2 ^ 2 + 4 * (y 0 ^ 2 + y 1 ^ 2) :=
    Real.sq_sqrt (by positivity)
  have h3 : 0 ≤ |y 2| := abs_nonneg _
  have h4 : |y 2| ^ 2 = y 2 ^ 2 := sq_abs _
  rw [bowlSize]
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [mul_nonneg h3 (sub_nonneg.2 h1)]

/-- The origin is on no bowl. -/
theorem bowl_ne_zero (hr : 0 < r) (x : VecThree) : bowl r x ≠ 0 := by
  intro h
  have e : ∀ i, bowl r x i = 0 := fun i => by rw [h]; rfl
  have hc : r * Real.exp (-x 2) ≠ 0 := by positivity
  have e0 : x 0 = 0 := by simpa [bowl_apply, hr.ne'] using e 0
  have e1 : x 1 = 0 := by simpa [bowl_apply, hr.ne'] using e 1
  have e2 := e 2
  simp [bowl_apply, hr.ne', e0, e1] at e2

/-- The points of the lower half space other than the origin are on the bowls over the disc. -/
theorem exists_bowl_eq (hr : 0 < r) {y : VecThree} (hy : y 2 ≤ 0) (hy0 : y ≠ 0) :
    ∃ x, ‖planeCoord x‖ ≤ 1 ∧ bowl r x = y := by
  have hn : 0 < bowlSize y := by
    have h1 := norm_le_bowlSize y
    have h2 : 0 < ‖y‖ := norm_pos_iff.2 hy0
    linarith
  have hs : y 0 ^ 2 + y 1 ^ 2 = bowlSize y * (bowlSize y + y 2) := by
    have h2 : √(y 2 ^ 2 + 4 * (y 0 ^ 2 + y 1 ^ 2)) ^ 2 = y 2 ^ 2 + 4 * (y 0 ^ 2 + y 1 ^ 2) :=
      Real.sq_sqrt (by positivity)
    rw [bowlSize, abs_of_nonpos hy]
    linear_combination -(1 / 4) * h2
  set c := bowlSize y with hc
  refine ⟨!₂[y 0 / c, y 1 / c, -Real.log (c / r)], ?_, ?_⟩
  · refine (abs_le_of_sq_le_sq' ?_ zero_le_one).2
    rw [norm_planeCoord_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_pow]
    rw [← add_div, hs, one_pow, div_le_one (by positivity)]
    nlinarith
  · have h1 : r * Real.exp (Real.log (c / r)) = c := by
      rw [Real.exp_log (by positivity)]
      field_simp
    have h2 : c * ((y 0 ^ 2 + y 1 ^ 2) / c ^ 2 - 1) = y 2 := by
      rw [hs]
      field_simp
      ring
    rw [bowl_apply]
    ext i
    fin_cases i
    · simp [h1, mul_div_cancel₀ _ hn.ne']
    · simp [h1, mul_div_cancel₀ _ hn.ne']
    · simp [h1, div_pow, ← add_div, h2]

end FurtherProofs.KuperbergFramed

end
