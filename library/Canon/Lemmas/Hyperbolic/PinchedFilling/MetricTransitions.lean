import Canon.Lemmas.Hyperbolic.Horospherical
import Canon.Lemmas.Riemannian.MetricPullback
import Canon.Lemmas.Riemannian.TubeWarp

/-!
# Changes of coordinates between the warped metrics of a filled cusp

The metric of a filled cusp is written in three systems of coordinates of three-space: the
horospherical coordinates of hyperbolic space, with the metric `dr² + e^{2r} (dx² + dy²)`; the
coordinates `(r, x, y)` of the tube around the core of the filling, with the metric
`dr² + F(r)² dx² + H(r)² dy²` for `F = c tubeF ρ` and `H = c tubeH ρ`; and, near the core,
horospherical coordinates again.  This file shows that the changes of coordinates pull these
metrics back to one another, in the sense of `Riemannian.PullsBackNear`:

* translations in `x` and `y` preserve every warped metric (`pullsBackNear_add_const`);
* the affine map `cuspAffine e R : (r, x, y) ↦ (r - R, e (x + i y))`, for a unit complex number
  `e`, pulls `dr² + f(r)² dx² + h(r)² dy²` back to the same metric with `f`, `h` shifted by `R`
  (`pullsBackNear_cuspAffine`);
* isometries of hyperbolic space preserve `dr² + e^{2r} (dx² + dy²)`
  (`pullsBackNear_horo_isometry`);
* the tube metric is `dr² + e^{2(r - R)} (dx² + dy²)` at distance more than `ρ + 1` from the
  core when `c = 2 e^{-R}` (`warpedMetric_tube_of_lt`), and `dr² + c² sinh² r dx² + c² cosh² r dy²`
  at distance less than `ρ` (`warpedMetric_tube_of_gt`);
* hence, far from the core, the affine map of the cusp followed by an isometry of hyperbolic
  space pulls the hyperbolic metric back to the metric of the tube
  (`pullsBackNear_tube_horo`), and its inverse does the converse (`pullsBackNear_horo_tube`).
-/

open scoped Topology ContDiff
open Riemannian

noncomputable section

namespace Hyperbolic

namespace PinchedFilling

/-- A warped metric at a point depends only on the values of the two warping functions at the
first coordinate of the point. -/
theorem warpedMetric_congr {f h f' h' : ℝ → ℝ} {y : E3} (hf : f (y 0) = f' (y 0))
    (hh : h (y 0) = h' (y 0)) : warpedMetric f h y = warpedMetric f' h' y := by
  rw [warpedMetric, warpedMetric, hf, hh]

/-- Translations in the last two coordinates preserve every warped metric. -/
theorem pullsBackNear_add_const (f h : ℝ → ℝ) {s : E3} (hs : s 0 = 0) (y : E3) :
    PullsBackNear (warpedMetric f h) (warpedMetric f h) (fun z => z + s) y := by
  refine PullsBackNear.of_forall (fun z u v => ?_) y
  have hd : fderiv ℝ (fun z : E3 => z + s) z = ContinuousLinearMap.id ℝ E3 := by
    rw [fderiv_add_const, fderiv_fun_id]
  rw [hd, warpedMetric_apply, warpedMetric_apply]
  simp [hs]

/-- The linear map `(r, x, y) ↦ (r, e (x + i y))` of three-space, for a complex number `e`. -/
def cuspLinear (e : ℂ) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => !₂[y 0, e.re * y 1 - e.im * y 2, e.im * y 1 + e.re * y 2]
      map_add' := fun y z => by
        ext i
        fin_cases i
        · simp
        · simp
          ring
        · simp
          ring
      map_smul' := fun a y => by
        ext i
        fin_cases i
        · simp
        · simp
          ring
        · simp
          ring }

/-- The coordinates of `cuspLinear e y`. -/
theorem cuspLinear_apply (e : ℂ) (y : E3) :
    cuspLinear e y = !₂[y 0, e.re * y 1 - e.im * y 2, e.im * y 1 + e.re * y 2] :=
  rfl

/-- The affine map `(r, x, y) ↦ (r - R, e (x + i y))` of three-space: the change from the
coordinates of a cusp, in which the slope runs along the `x`-axis, to horospherical
coordinates. -/
def cuspAffine (e : ℂ) (R : ℝ) (y : E3) : E3 :=
  cuspLinear e y + !₂[-R, 0, 0]

/-- The coordinates of `cuspAffine e R y`. -/
theorem cuspAffine_apply (e : ℂ) (R : ℝ) (y : E3) :
    cuspAffine e R y = !₂[y 0 - R, e.re * y 1 - e.im * y 2, e.im * y 1 + e.re * y 2] := by
  rw [cuspAffine, cuspLinear_apply]
  ext i
  fin_cases i
  · simp
    ring
  · simp
  · simp

/-- The affine map `cuspAffine e R` is smooth. -/
theorem contDiff_cuspAffine (e : ℂ) (R : ℝ) : ContDiff ℝ ∞ (cuspAffine e R) :=
  (cuspLinear e).contDiff.add contDiff_const

/-- The derivative of the affine map `cuspAffine e R` is its linear part. -/
theorem fderiv_cuspAffine (e : ℂ) (R : ℝ) (y : E3) :
    fderiv ℝ (cuspAffine e R) y = cuspLinear e :=
  ((cuspLinear e).hasFDerivAt.add_const _).fderiv

/-- The point of the upper half-space with horospherical coordinates `cuspAffine e R y` is
`(e (x + i y), e^{R - r})`. -/
theorem horo_symm_cuspAffine (e : ℂ) (R : ℝ) (y : E3) :
    UpperHalfSpace.horo.symm (cuspAffine e R y) =
      UpperHalfSpace.mk (e * ⟨y 1, y 2⟩) (Real.exp (R - y 0)) (Real.exp_pos _) := by
  rw [UpperHalfSpace.horo_symm_apply, cuspAffine_apply]
  refine UpperHalfSpace.ext ?_ ?_
  · rw [UpperHalfSpace.mk_z, UpperHalfSpace.mk_z]
    apply Complex.ext
    · simp
    · simp
      ring
  · rw [UpperHalfSpace.mk_t, UpperHalfSpace.mk_t]
    simp

/-- The affine map `cuspAffine e R` for the inverse data undoes `cuspAffine e R`, when `e` is a
unit complex number. -/
theorem cuspAffine_conj_cuspAffine {e : ℂ} (he : ‖e‖ = 1) (R : ℝ) (y : E3) :
    cuspAffine (starRingEnd ℂ e) (-R) (cuspAffine e R y) = y := by
  have h1 : e.re * e.re + e.im * e.im = 1 := by
    have := Complex.normSq_apply e
    rw [Complex.normSq_eq_norm_sq, he] at this
    linarith
  rw [cuspAffine_apply, cuspAffine_apply]
  ext i
  fin_cases i
  · simp
  · simp
    linear_combination (y 1) * h1
  · simp
    linear_combination (y 2) * h1

/-- **The affine change of coordinates of a cusp.**  For a unit complex number `e`, the map
`cuspAffine e R` pulls the warped metric `dr² + f(r)² dx² + h(r)² dy²` with `f = h` back to the
warped metric with both functions shifted by `R`. -/
theorem pullsBackNear_cuspAffine {e : ℂ} (he : ‖e‖ = 1) (R : ℝ) (f : ℝ → ℝ) (y : E3) :
    PullsBackNear (warpedMetric (fun r => f (r - R)) fun r => f (r - R)) (warpedMetric f f)
      (cuspAffine e R) y := by
  refine PullsBackNear.of_forall (fun z u v => ?_) y
  have h1 : e.re * e.re + e.im * e.im = 1 := by
    have := Complex.normSq_apply e
    rw [Complex.normSq_eq_norm_sq, he] at this
    linarith
  rw [fderiv_cuspAffine, warpedMetric_apply, warpedMetric_apply, cuspLinear_apply,
    cuspLinear_apply, cuspAffine_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  linear_combination (-(f (z 0 - R) ^ 2 * (u 1 * v 1 + u 2 * v 2))) * h1

/-- Every isometry of hyperbolic space, read in horospherical coordinates, preserves the metric
`dr² + e^{2r} (dx² + dy²)`. -/
theorem pullsBackNear_horo_isometry (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (y : E3) :
    PullsBackNear (warpedMetric Real.exp Real.exp) (warpedMetric Real.exp Real.exp)
      (fun z : E3 => UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm z))) y :=
  PullsBackNear.of_forall (fun z u v => (warpedMetric_horo_isometry γ z u v).symm) y

/-- Far from the core, the metric of the tube is the metric `dr² + e^{2 (r - R)} (dx² + dy²)` of
the cusp, when `c = 2 e^{-R}`. -/
theorem warpedMetric_tube_of_lt {ρ c R : ℝ} (hc : c = 2 * Real.exp (-R)) {y : E3}
    (hy : ρ + 1 < y 0) :
    ∀ᶠ z in 𝓝 y, warpedMetric (fun r => c * tubeF ρ r) (fun r => c * tubeH ρ r) z =
      warpedMetric (fun r => Real.exp (r - R)) (fun r => Real.exp (r - R)) z := by
  have hopen : IsOpen {z : E3 | ρ + 1 < z 0} :=
    isOpen_lt continuous_const (coord 0).continuous
  filter_upwards [hopen.mem_nhds hy] with z hz
  have hz' : ρ + 1 ≤ z 0 := le_of_lt hz
  refine warpedMetric_congr ?_ ?_
  · rw [tubeF_of_ge hz', hc, sub_eq_add_neg, Real.exp_add]
    ring
  · rw [tubeH_of_ge hz', hc, sub_eq_add_neg, Real.exp_add]
    ring

/-- Near the core, the metric of the tube is `dr² + c² sinh² r dx² + c² cosh² r dy²`. -/
theorem warpedMetric_tube_of_gt {ρ : ℝ} (c : ℝ) {y : E3} (hy : y 0 < ρ) :
    ∀ᶠ z in 𝓝 y, warpedMetric (fun r => c * tubeF ρ r) (fun r => c * tubeH ρ r) z =
      warpedMetric (fun r => c * Real.sinh r) (fun r => c * Real.cosh r) z := by
  have hopen : IsOpen {z : E3 | z 0 < ρ} :=
    isOpen_lt (coord 0).continuous continuous_const
  filter_upwards [hopen.mem_nhds hy] with z hz
  have hz' : z 0 ≤ ρ := le_of_lt hz
  refine warpedMetric_congr ?_ ?_
  · rw [tubeF_of_le hz']
  · rw [tubeH_of_le hz']

/-- **From the tube to the thick part.**  Far from the core, the change of coordinates from
the tube to horospherical coordinates, the affine map of the cusp followed by an isometry of
hyperbolic space, pulls the hyperbolic metric back to the metric of the tube. -/
theorem pullsBackNear_tube_horo {ρ c R : ℝ} (hc : c = 2 * Real.exp (-R)) {e : ℂ} (he : ‖e‖ = 1)
    (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) {y : E3} (hy : ρ + 1 < y 0) :
    PullsBackNear (warpedMetric (fun r => c * tubeF ρ r) fun r => c * tubeH ρ r)
      (warpedMetric Real.exp Real.exp)
      (fun z => UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm (cuspAffine e R z)))) y :=
  ((pullsBackNear_cuspAffine he R Real.exp y).comp (pullsBackNear_horo_isometry γ _)
    ((contDiff_cuspAffine e R).contDiffAt.of_le (by simp))
    ((contDiff_horo_isometry γ).contDiffAt.of_le (by simp))).congr_left
    (warpedMetric_tube_of_lt hc hy)

/-- **From the thick part to the tube.**  Far from the core, the change of coordinates from
horospherical coordinates to the tube, an isometry of hyperbolic space followed by the inverse
of the affine map of the cusp, pulls the metric of the tube back to the hyperbolic metric. -/
theorem pullsBackNear_horo_tube {ρ c R : ℝ} (hc : c = 2 * Real.exp (-R)) {e : ℂ} (he : ‖e‖ = 1)
    (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) {y : E3}
    (hy : ρ + 1 < cuspAffine (starRingEnd ℂ e) (-R)
      (UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm y))) 0) :
    PullsBackNear (warpedMetric Real.exp Real.exp)
      (warpedMetric (fun r => c * tubeF ρ r) fun r => c * tubeH ρ r)
      (fun z => cuspAffine (starRingEnd ℂ e) (-R)
        (UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm z)))) y := by
  have he' : ‖starRingEnd ℂ e‖ = 1 := by rw [RCLike.norm_conj, he]
  have h1 := pullsBackNear_cuspAffine he' (-R) (fun r => Real.exp (r - R))
    (UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm y)))
  have e1 : (fun r : ℝ => Real.exp (r - -R - R)) = Real.exp := by
    funext r
    congr 1
    ring
  rw [e1] at h1
  have hA : ContDiffAt ℝ 1 (cuspAffine (starRingEnd ℂ e) (-R))
      (UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm y))) :=
    (contDiff_cuspAffine _ _).contDiffAt.of_le (by simp)
  have hγ : ContDiffAt ℝ 1 (fun z : E3 => UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm z)))
      y := (contDiff_horo_isometry γ).contDiffAt.of_le (by simp)
  have h2 := (pullsBackNear_horo_isometry γ y).comp h1 hγ hA
  exact h2.congr_right (ContinuousAt.comp (f := fun z : E3 =>
    UpperHalfSpace.horo (γ (UpperHalfSpace.horo.symm z))) hA.continuousAt hγ.continuousAt)
    (warpedMetric_tube_of_lt hc hy)

end PinchedFilling

end Hyperbolic
