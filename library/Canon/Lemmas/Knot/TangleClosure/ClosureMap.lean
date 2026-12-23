/-
The gluing map of the cylinder over the disc into the thickened annulus.
-/
import Canon.Khovanov.TangleHomology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# The map of `D × ℝ` onto a solid torus in the thickened annulus

`Knot.closureMap` has period `1` in the height, is injective on the open disc times one period and
has smooth local left inverses, so that it keeps immersions.

## Main results

* `Knot.closureMap_eq_iff`: two points have one image exactly when they differ by a whole height.
* `Knot.closureMap_mem_thickenedAnnulus`: the open solid torus lies inside `A × I`.
* `Knot.closureChart_closureMap`: a smooth local left inverse around each height.
* `Knot.deriv_closureMap_comp_ne_zero`: immersed curves stay immersed.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace Knot

/-- The gluing map is smooth. -/
theorem contDiff_closureMap : ContDiff ℝ ∞ closureMap := by
  have hre : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have ht : ContDiff ℝ ∞ fun p : ℂ × ℝ => 2 * π * p.2 := contDiff_const.mul contDiff_snd
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_const.add (hre.div_const 2)).mul (contDiff_cos.comp ht)
  · exact (contDiff_const.add (hre.div_const 2)).mul (contDiff_sin.comp ht)
  · exact contDiff_const.sub (him.div_const 2)

/-- The gluing map has period `1` in the height. -/
theorem closureMap_add_int (p : ℂ × ℝ) (k : ℤ) :
    closureMap (p.1, p.2 + k) = closureMap p := by
  have h : 2 * π * (p.2 + k) = 2 * π * p.2 + k * (2 * π) := by ring
  simp [closureMap, h, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The radius of a point over the open disc is positive. -/
theorem closureRadius_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < 3 / 2 + z.re / 2 := by
  linarith [abs_le.1 (Complex.abs_re_le_norm z)]

/-- Points over the open disc lie in the interior of the thickened annulus. -/
theorem closureMap_mem_thickenedAnnulus {p : ℂ × ℝ} (hp : ‖p.1‖ < 1) :
    closureMap p ∈ thickenedAnnulus := by
  have hre := abs_lt.1 ((Complex.abs_re_le_norm p.1).trans_lt hp)
  have him := abs_lt.1 ((Complex.abs_im_le_norm p.1).trans_lt hp)
  have hsq : ((3 / 2 + p.1.re / 2) * Real.cos (2 * π * p.2)) ^ 2 +
      ((3 / 2 + p.1.re / 2) * Real.sin (2 * π * p.2)) ^ 2 = (3 / 2 + p.1.re / 2) ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  simp only [thickenedAnnulus, closureMap, mem_ofPred_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hsq]; nlinarith
  · rw [hsq]; nlinarith
  · linarith
  · linarith

/-- Two points over the open disc have one image exactly when they lie over one point of the disc
at heights that differ by a whole number. -/
theorem closureMap_eq_iff {p q : ℂ × ℝ} (hp : ‖p.1‖ < 1) (hq : ‖q.1‖ < 1) :
    closureMap p = closureMap q ↔ p.1 = q.1 ∧ ∃ k : ℤ, p.2 = q.2 + k := by
  refine ⟨fun h => ?_, fun ⟨h1, k, hk⟩ => ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp only [closureMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have hrp := closureRadius_pos hp
    have hrq := closureRadius_pos hq
    have hr : 3 / 2 + p.1.re / 2 = 3 / 2 + q.1.re / 2 := by
      refine (sq_eq_sq₀ hrp.le hrq.le).1 ?_
      calc (3 / 2 + p.1.re / 2) ^ 2
          = ((3 / 2 + p.1.re / 2) * Real.cos (2 * π * p.2)) ^ 2 +
            ((3 / 2 + p.1.re / 2) * Real.sin (2 * π * p.2)) ^ 2 := by
            rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
        _ = (3 / 2 + q.1.re / 2) ^ 2 := by
            rw [h0, h1, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
    rw [← hr] at h0 h1
    have hc := mul_left_cancel₀ hrp.ne' h0
    have hs := mul_left_cancel₀ hrp.ne' h1
    have hang : (2 * π * p.2 : Real.Angle) = (2 * π * q.2 : ℝ) :=
      Real.Angle.cos_sin_inj hc hs
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
    refine ⟨Complex.ext (by linarith) (by linarith), k, ?_⟩
    have hπ : (2 * π) ≠ 0 := by positivity
    have : 2 * π * (p.2 - q.2 - k) = 0 := by linear_combination hk
    linarith [(mul_eq_zero.1 this).resolve_left hπ]
  · rw [show p = (q.1, q.2 + k) from Prod.ext h1 hk, closureMap_add_int]

/-- Over one period of the height, the gluing map is injective. -/
theorem eq_of_closureMap_eq {p q : ℂ × ℝ} (hp : ‖p.1‖ < 1) (hq : ‖q.1‖ < 1)
    (hp' : p.2 ∈ Ico (0 : ℝ) 1) (hq' : q.2 ∈ Ico (0 : ℝ) 1) (h : closureMap p = closureMap q) :
    p = q := by
  obtain ⟨h1, k, hk⟩ := (closureMap_eq_iff hp hq).1 h
  have hk1 : (k : ℝ) < 1 := by linarith [hp'.2, hq'.1]
  have hk2 : (-1 : ℝ) < k := by linarith [hp'.1, hq'.2]
  have : k = 0 := by
    have a : k < 1 := by exact_mod_cast hk1
    have b : -1 < k := by exact_mod_cast hk2
    omega
  exact Prod.ext h1 (by simp [hk, this])

/-- The radial coordinate of a point of space in the half-space at the height `a`. -/
def chartX (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  v 0 * Real.cos (2 * π * a) + v 1 * Real.sin (2 * π * a)

/-- The transverse coordinate of a point of space in the half-space at the height `a`. -/
def chartY (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -v 0 * Real.sin (2 * π * a) + v 1 * Real.cos (2 * π * a)

/-- A left inverse of the gluing map near the half-plane at the height `a`. -/
def closureChart (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ :=
  ((2 * (Real.sqrt (chartX a v ^ 2 + chartY a v ^ 2) - 3 / 2) : ℝ) +
      ((1 - 2 * v 2 : ℝ) : ℂ) * Complex.I,
    a + Real.arctan (chartY a v / chartX a v) / (2 * π))

/-- The radial coordinate of an image. -/
theorem chartX_closureMap (a : ℝ) (p : ℂ × ℝ) :
    chartX a (closureMap p) = (3 / 2 + p.1.re / 2) * Real.cos (2 * π * (p.2 - a)) := by
  simp only [chartX, closureMap, Matrix.cons_val_zero, Matrix.cons_val_one, mul_sub, Real.cos_sub]
  ring

/-- The transverse coordinate of an image. -/
theorem chartY_closureMap (a : ℝ) (p : ℂ × ℝ) :
    chartY a (closureMap p) = (3 / 2 + p.1.re / 2) * Real.sin (2 * π * (p.2 - a)) := by
  simp only [chartY, closureMap, Matrix.cons_val_zero, Matrix.cons_val_one, mul_sub, Real.sin_sub]
  ring

/-- The radial coordinate is positive near the height `a`. -/
theorem chartX_closureMap_pos {a : ℝ} {p : ℂ × ℝ} (hp : ‖p.1‖ < 1) (ha : |p.2 - a| < 1 / 4) :
    0 < chartX a (closureMap p) := by
  rw [chartX_closureMap]
  refine mul_pos (closureRadius_pos hp) (Real.cos_pos_of_mem_Ioo ?_)
  obtain ⟨h1, h2⟩ := abs_lt.1 ha
  constructor <;> nlinarith [Real.pi_pos]

/-- **The chart is a left inverse near the height `a`.** -/
theorem closureChart_closureMap {a : ℝ} {p : ℂ × ℝ} (hp : ‖p.1‖ < 1) (ha : |p.2 - a| < 1 / 4) :
    closureChart a (closureMap p) = p := by
  have hr := closureRadius_pos hp
  have hcos := chartX_closureMap_pos hp ha
  rw [chartX_closureMap] at hcos
  obtain ⟨h1, h2⟩ := abs_lt.1 ha
  have htan : Real.arctan (Real.tan (2 * π * (p.2 - a))) = 2 * π * (p.2 - a) :=
    Real.arctan_tan (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hc : Real.cos (2 * π * (p.2 - a)) ≠ 0 := (pos_of_mul_pos_right hcos hr.le).ne'
  have hsqrt : Real.sqrt (chartX a (closureMap p) ^ 2 + chartY a (closureMap p) ^ 2) =
      3 / 2 + p.1.re / 2 := by
    rw [chartX_closureMap, chartY_closureMap, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq,
      mul_one, Real.sqrt_sq hr.le]
  have hv2 : closureMap p 2 = 1 / 2 - p.1.im / 2 := by simp [closureMap]
  have hquot : chartY a (closureMap p) / chartX a (closureMap p) =
      Real.tan (2 * π * (p.2 - a)) := by
    rw [chartX_closureMap, chartY_closureMap, Real.tan_eq_sin_div_cos, mul_div_mul_left _ _ hr.ne']
  unfold closureChart
  rw [hsqrt, hv2, hquot, htan]
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp; ring
  · simp; ring
  · field_simp; ring

/-- The chart is smooth where the radial coordinate is positive. -/
theorem contDiffAt_closureChart {a : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < chartX a v) :
    ContDiffAt ℝ ∞ (closureChart a) v := by
  have hc : ∀ i, ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 3) => w i := fun i =>
    (contDiff_euclidean.1 contDiff_id) i
  have hX : ContDiff ℝ ∞ (chartX a) :=
    ((hc 0).mul contDiff_const).add ((hc 1).mul contDiff_const)
  have hY : ContDiff ℝ ∞ (chartY a) :=
    ((hc 0).neg.mul contDiff_const).add ((hc 1).mul contDiff_const)
  have hne : chartX a v ^ 2 + chartY a v ^ 2 ≠ 0 := by positivity
  refine ContDiffAt.prodMk ?_ ?_
  · refine ContDiffAt.add (Complex.ofRealCLM.contDiff.contDiffAt.comp v ?_)
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_const.mul (hc 2)))).contDiffAt.mul
        contDiffAt_const)
    exact contDiffAt_const.mul
      ((((hX.pow 2).add (hY.pow 2)).contDiffAt.sqrt hne).sub contDiffAt_const)
  · exact contDiffAt_const.add ((Real.contDiff_arctan.contDiffAt.comp v
      (hY.contDiffAt.div hX.contDiffAt hv.ne')).div_const _)

/-- The chart is a left inverse near the point. -/
theorem eventually_closureChart_closureMap {p : ℂ × ℝ} (hp : ‖p.1‖ < 1) :
    ∀ᶠ q in nhds p, closureChart p.2 (closureMap q) = q := by
  have h1 : ∀ᶠ q : ℂ × ℝ in nhds p, ‖q.1‖ < 1 :=
    (isOpen_lt continuous_fst.norm continuous_const).mem_nhds hp
  have h2 : ∀ᶠ q : ℂ × ℝ in nhds p, |q.2 - p.2| < 1 / 4 :=
    (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const).mem_nhds (by simp)
  filter_upwards [h1, h2] with q hq hq' using closureChart_closureMap hq hq'

/-- **A curve over the open disc keeps a nonzero velocity under the gluing map.** -/
theorem deriv_closureMap_comp_ne_zero {e : ℝ → ℂ × ℝ} {s : ℝ} (hd : DifferentiableAt ℝ e s)
    (he : ‖(e s).1‖ < 1) (hne : deriv e s ≠ 0) : deriv (fun x => closureMap (e x)) s ≠ 0 := by
  intro h0
  apply hne
  have hχ : DifferentiableAt ℝ (closureChart (e s).2) (closureMap (e s)) :=
    (contDiffAt_closureChart (chartX_closureMap_pos he (by simp))).differentiableAt (by simp)
  have hcomp : DifferentiableAt ℝ (fun x => closureMap (e x)) s :=
    (contDiff_closureMap.differentiable (by simp) _).comp s hd
  have heq : (fun x => closureChart (e s).2 (closureMap (e x))) =ᶠ[nhds s] e :=
    hd.continuousAt.eventually (eventually_closureChart_closureMap he)
  rw [← heq.deriv_eq]
  have := hχ.hasFDerivAt.comp_hasDerivAt s hcomp.hasDerivAt
  rw [h0, map_zero] at this
  exact this.deriv

end Knot
