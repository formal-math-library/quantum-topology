/-
The saddle between two smoothings of a crossing as a moving curve in the plane.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.SaddleForm

/-!
# The saddle as a moving curve in the plane

In a chart at a crossing the saddle between the two smoothings lies, at every time, over a curve in
the plane of the last two coordinates, and the first coordinate over a point of this plane is the
same at all times.

## Main definitions and results

* `FurtherProofs.SingularCube.chartHeight`: the first coordinate over a point.
* `FurtherProofs.SingularCube.chartLevel`: the equation of the curves.
* `FurtherProofs.SingularCube.turnEquation_one_eq_zero_iff`: the saddle by these functions.
* `FurtherProofs.SingularCube.chartHeight_det_pos`: the height grows along the curves.
-/

open scoped ContDiff
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

/-- The first coordinate of the saddle over a point of the plane of the last two coordinates. -/
def chartHeight (p : ℝ × ℝ) : ℝ := √3 * (p.1 * p.2) * shear (3 * (p.1 ^ 2 + p.2 ^ 2))

/-- The equation of the curves under the saddle, where `s` is the value of the time function. -/
def chartLevel (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  3 * p.2 ^ 2 - 3 * p.1 ^ 2 + s * bend (2 - 3 * (p.1 ^ 2 + p.2 ^ 2))

/-- **The saddle over the plane.** -/
theorem turnEquation_one_eq_zero_iff (t : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    turnEquation 1 (t, q) = 0 ↔
      q 0 = chartHeight (q 1, q 2) ∧ chartLevel (saddleTime t) (q 1, q 2) = 0 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : √3 ≠ 0 := by positivity
  refine saddleEquation_eq_zero.trans (and_congr ?_ ?_)
  · show √3 * q 0 - √3 * q 2 * (√3 * q 1) * shear ((√3 * q 2) ^ 2 + (√3 * q 1) ^ 2) = 0 ↔ _
    rw [mul_pow, mul_pow, h3, chartHeight, sub_eq_zero, show 3 * q 2 ^ 2 + 3 * q 1 ^ 2 =
      3 * (q 1 ^ 2 + q 2 ^ 2) by ring]
    constructor
    · intro h
      refine mul_left_cancel₀ h0 (h.trans ?_)
      ring
    · intro h
      rw [h]
      ring
  · show (√3 * q 1) ^ 2 - (√3 * q 2) ^ 2 - saddleTime t *
      bend (2 - ((√3 * q 2) ^ 2 + (√3 * q 1) ^ 2)) = 0 ↔ _
    rw [mul_pow, mul_pow, h3, chartLevel, show 3 * q 2 ^ 2 + 3 * q 1 ^ 2 =
      3 * (q 1 ^ 2 + q 2 ^ 2) by ring]
    constructor <;> intro h <;> linarith

/-- The first coordinate is smooth. -/
theorem contDiff_chartHeight : ContDiff ℝ ∞ chartHeight := by
  refine (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => √3 * (p.1 * p.2)).mul
    (contDiff_iff_contDiffAt.2 fun p => ?_)
  exact (contDiffAt_shear (by positivity)).comp (f := fun p : ℝ × ℝ => 3 * (p.1 ^ 2 + p.2 ^ 2)) p
    (by fun_prop)

/-- The equation is smooth. -/
theorem contDiff_chartLevel (s : ℝ) : ContDiff ℝ ∞ (chartLevel s) :=
  (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => 3 * p.2 ^ 2 - 3 * p.1 ^ 2).add
    (contDiff_const.mul (contDiff_bend.comp (by fun_prop)))

/-- The first coordinate is at most half of the distance from the crossing. -/
theorem chartHeight_sq_le (p : ℝ × ℝ) : chartHeight p ^ 2 ≤ (p.1 ^ 2 + p.2 ^ 2) / 2 := by
  have hr : 0 ≤ 3 * (p.1 ^ 2 + p.2 ^ 2) := by positivity
  have h0 := shear_radicand_pos hr
  have hb := bend_nonneg (2 - 3 * (p.1 ^ 2 + p.2 ^ 2))
  rw [chartHeight, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), shear_sq hr, mul_div_assoc',
    div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (p.1 ^ 2 - p.2 ^ 2), mul_nonneg hr hb]

/-- **The first coordinate grows along the curves**, if they run with the larger values of the
equation on their left. -/
theorem chartHeight_det_pos {s : ℝ} {p : ℝ × ℝ} (hp : p ≠ 0) (h : chartLevel s p = 0) :
    0 < fderiv ℝ chartHeight p (1, 0) * fderiv ℝ (chartLevel s) p (0, 1) -
      fderiv ℝ chartHeight p (0, 1) * fderiv ℝ (chartLevel s) p (1, 0) := by
  set r := 3 * (p.1 ^ 2 + p.2 ^ 2) with hr
  have hr0 : 0 ≤ r := by positivity
  have h1 := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
  have h2 := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
  have hdr := ((h1.pow 2).add (h2.pow 2)).const_mul 3
  have hS := (hasDerivAt_shear hr0).comp_hasFDerivAt p hdr
  have hB := (contDiff_bend.differentiable (by simp) (2 - r)).hasDerivAt.comp_hasFDerivAt p
    (hdr.const_sub 2)
  have hH := ((h1.mul h2).const_mul √3).mul hS
  have hL := (((h2.pow 2).const_mul 3).sub ((h1.pow 2).const_mul 3)).add (hB.const_mul s)
  rw [show fderiv ℝ chartHeight p = _ from hH.fderiv,
    show fderiv ℝ (chartLevel s) p = _ from hL.fderiv]
  set S := shear r with hSdef
  set b' := deriv bend (2 - r) with hb'
  have hneg := neg_of_saddle (r := r) (A := 3 * p.2 ^ 2) (B := 3 * p.1 ^ 2) (s := S)
    (s' := -((1 - b') * S ^ 3 / 4)) (b := bend (2 - r)) (b' := b') (τ := s) (τ' := 0) (m := 1)
    (n := 1) (by rw [hr]; ring) (by positivity) (by positivity) (shear_pos hr0) ?_ rfl
    (bend_nonneg _) (deriv_bend_nonneg _) le_rfl ?_ one_pos one_pos fun h0 => ?_
  · have h3 : 0 < √3 := by positivity
    simp
    nlinarith
  · rw [hSdef, shear_sq hr0]
    exact div_mul_cancel₀ _ (by linarith [shear_radicand_pos hr0])
  · rw [chartLevel] at h
    linarith
  · exfalso
    refine hp (Prod.ext ?_ ?_) <;> refine sq_eq_zero_iff.1 (le_antisymm ?_ (sq_nonneg _)) <;>
      nlinarith [sq_nonneg p.1, sq_nonneg p.2]

/-- Away from the crossing the equation is that of the diagonals. -/
theorem fderiv_chartLevel_of_lt (s : ℝ) {p : ℝ × ℝ} (hp : 7 / 4 < 3 * (p.1 ^ 2 + p.2 ^ 2)) :
    fderiv ℝ (chartLevel s) p (1, 0) = -(6 * p.1) := by
  have h1 := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
  have h2 := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
  have h3 := (((h2.pow 2).const_mul 3).sub ((h1.pow 2).const_mul 3)).congr_of_eventuallyEq
    (f₁ := chartLevel s) ?_
  · rw [h3.fderiv]
    simp
    ring
  · have hc : ContinuousAt (fun p : ℝ × ℝ => 3 * (p.1 ^ 2 + p.2 ^ 2)) p := by fun_prop
    filter_upwards [hc.eventually_const_lt hp] with x hx
    rw [chartLevel, bend_of_le (by linarith), mul_zero, add_zero]
    rfl

end FurtherProofs.SingularCube
