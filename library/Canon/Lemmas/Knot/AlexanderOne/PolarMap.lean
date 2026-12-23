/-
Maps of the plane given in polar coordinates.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Maps of the plane given in polar coordinates

A map `F` of radius, angle and a parameter that has period `2π` in the angle descends to the
plane; it is smooth off the centre, and its differential there is bijective where that of `F` is
injective, the dimensions being equal.

## Main results

* `Knot.AlexanderOne.contDiffAt_polarMap`: smoothness off the centre.
* `Knot.AlexanderOne.polarMap_polarPoint`: the values at points given in polar coordinates.
* `Knot.AlexanderOne.bijective_fderiv_polarMap`: the differential off the centre.
-/

open scoped ContDiff Topology
open Set Real Function Module

noncomputable section

namespace Knot.AlexanderOne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The point with polar coordinates `r`, `t`. -/
def polarPoint (r t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[r * cos t, r * sin t]

/-- A point of the plane as a complex number. -/
def toComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight Complex.I

/-- The map of the plane and the parameters given by `F` in polar coordinates. -/
def polarMap (F : ℝ × ℝ × V → X) (q : EuclideanSpace ℝ (Fin 2) × V) : X :=
  F (‖q.1‖, (toComplex q.1).arg, q.2)

/-- The length of a point given in polar coordinates. -/
theorem norm_polarPoint {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖polarPoint r t‖ = r := by
  rw [EuclideanSpace.norm_eq]
  simp only [polarPoint, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  rw [show (r * cos t) ^ 2 + (r * sin t) ^ 2 = r ^ 2 by
    linear_combination r ^ 2 * sin_sq_add_cos_sq t, sqrt_sq hr]

/-- A point given in polar coordinates, as a complex number. -/
theorem toComplex_polarPoint (r t : ℝ) :
    toComplex (polarPoint r t) = (r : ℂ) * (Complex.cos t + Complex.sin t * Complex.I) := by
  apply Complex.ext <;>
    simp [toComplex, polarPoint, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]

/-- The complex number of a point of the plane is zero only at the centre. -/
theorem toComplex_ne_zero {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) : toComplex p ≠ 0 := by
  intro h
  refine hp (PiLp.ext fun i => ?_)
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp [toComplex] at h0 h1
  fin_cases i <;> simpa

/-- A point of the plane is given by its length and angle. -/
theorem polarPoint_norm_arg (p : EuclideanSpace ℝ (Fin 2)) :
    polarPoint ‖p‖ (toComplex p).arg = p := by
  have hnorm : ‖toComplex p‖ = ‖p‖ := by
    rw [Complex.norm_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [toComplex, Complex.normSq_apply, sq]
  rw [← hnorm]
  refine PiLp.ext fun i => ?_
  fin_cases i <;>
    simp [polarPoint, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, toComplex]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- A map periodic in the angle sees only the angle modulo `2π`. -/
theorem eq_of_angle_eq {F : ℝ × ℝ × V → X}
    (hF : ∀ r v, Periodic (fun t => F (r, t, v)) (2 * π)) {θ θ' : ℝ}
    (h : (θ : Real.Angle) = θ') (r : ℝ) (v : V) : F (r, θ, v) = F (r, θ', v) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  rw [show θ = θ' + k * (2 * π) by linarith]
  exact (hF r v).int_mul k θ'

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The values of a map given in polar coordinates. -/
theorem polarMap_polarPoint {F : ℝ × ℝ × V → X}
    (hF : ∀ r v, Periodic (fun t => F (r, t, v)) (2 * π)) {r : ℝ} (hr : 0 < r) (t : ℝ) (v : V) :
    polarMap F (polarPoint r t, v) = F (r, t, v) := by
  show F (‖polarPoint r t‖, (toComplex (polarPoint r t)).arg, v) = _
  rw [norm_polarPoint hr.le]
  refine eq_of_angle_eq hF ?_ r v
  rw [toComplex_polarPoint]
  simpa using Complex.arg_mul_cos_add_sin_mul_I_coe_angle hr (t : Real.Angle)

/-- A map given in polar coordinates is smooth off the centre. -/
theorem contDiffAt_polarMap {F : ℝ × ℝ × V → X} (hc : ContDiff ℝ ∞ F)
    (hF : ∀ r v, Periodic (fun t => F (r, t, v)) (2 * π))
    {q : EuclideanSpace ℝ (Fin 2) × V} (hq : q.1 ≠ 0) : ContDiffAt ℝ ∞ (polarMap F) q := by
  set z₀ := toComplex q.1
  have hz₀ : z₀ ≠ 0 := toComplex_ne_zero hq
  let θ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p =>
    (Complex.log (toComplex p * starRingEnd ℂ z₀)).im + z₀.arg
  have hmem : toComplex q.1 * starRingEnd ℂ z₀ ∈ Complex.slitPlane := by
    rw [Complex.mul_conj]
    exact Complex.ofReal_mem_slitPlane.2 (Complex.normSq_pos.2 hz₀)
  have hθ : ContDiffAt ℝ ∞ θ q.1 :=
    (Complex.imCLM.contDiff.contDiffAt.comp q.1 (((Complex.contDiffAt_log hmem).restrict_scalars
      ℝ).comp q.1 (toComplex.contDiff.mul contDiff_const).contDiffAt)).add contDiffAt_const
  have hG : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × V => F (‖p.1‖, θ p.1, p.2)) q :=
    hc.contDiffAt.comp q (((contDiffAt_norm ℝ hq).comp q contDiffAt_fst).prodMk
      ((hθ.comp q contDiffAt_fst).prodMk contDiffAt_snd))
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst.continuousAt (x := q)).eventually_ne hq] with p hp
  refine eq_of_angle_eq hF ?_ _ _
  show ((toComplex p.1).arg : Real.Angle) = ((Complex.log _).im + z₀.arg : ℝ)
  rw [Complex.log_im, Real.Angle.coe_add,
    Complex.arg_mul_coe_angle (toComplex_ne_zero hp) ((map_ne_zero (starRingEnd ℂ)).2 hz₀),
    Complex.arg_conj_coe_angle]
  abel

/-- Off the centre the differential of a map given in polar coordinates is bijective where that
of `F` is injective. -/
theorem bijective_fderiv_polarMap [FiniteDimensional ℝ V] [FiniteDimensional ℝ X]
    {F : ℝ × ℝ × V → X} (hc : ContDiff ℝ ∞ F)
    (hF : ∀ r v, Periodic (fun t => F (r, t, v)) (2 * π))
    (hdim : finrank ℝ X = 2 + finrank ℝ V) {r : ℝ} (hr : 0 < r) {t : ℝ} {v : V}
    (hinj : Injective (fderiv ℝ F (r, t, v))) :
    Bijective (fderiv ℝ (polarMap F) (polarPoint r t, v)) := by
  let π' : ℝ × ℝ × V → EuclideanSpace ℝ (Fin 2) × V := fun q => (polarPoint q.1 q.2.1, q.2.2)
  have hπ : ContDiff ℝ ∞ π' := by
    refine ContDiff.prodMk (contDiff_euclidean.2 fun i => ?_) (contDiff_snd.comp contDiff_snd)
    fin_cases i
    · simpa [polarPoint] using contDiff_fst.mul (contDiff_cos.comp (contDiff_fst.comp contDiff_snd))
    · simpa [polarPoint] using contDiff_fst.mul (contDiff_sin.comp (contDiff_fst.comp contDiff_snd))
  have hne : polarPoint r t ≠ 0 := fun h => by
    have := norm_polarPoint hr.le t
    rw [h, norm_zero] at this
    exact hr.ne this
  have hd := (contDiffAt_polarMap hc hF (q := (polarPoint r t, v)) hne).differentiableAt (by simp)
  have heq : polarMap F ∘ π' =ᶠ[𝓝 (r, t, v)] F := by
    filter_upwards [(continuous_fst.continuousAt (x := (r, t, v))).eventually_mem
      (Ioi_mem_nhds hr)] with q hq
    exact polarMap_polarPoint hF hq q.2.1 q.2.2
  have hcomp : fderiv ℝ F (r, t, v) =
      (fderiv ℝ (polarMap F) (polarPoint r t, v)).comp (fderiv ℝ π' (r, t, v)) := by
    rw [← heq.fderiv_eq]
    exact fderiv_comp _ hd (hπ.differentiable (by simp) _)
  have hsurjF : Surjective (fderiv ℝ F (r, t, v)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ F (r, t, v) : ℝ × ℝ × V →ₗ[ℝ] X))
      (by simp [hdim]; omega)).1 hinj
  have hsurj : Surjective (fderiv ℝ (polarMap F) (polarPoint r t, v)) := fun x => by
    obtain ⟨y, hy⟩ := hsurjF x
    exact ⟨fderiv ℝ π' (r, t, v) y, by rw [← hy, hcomp]; rfl⟩
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (polarMap F) (polarPoint r t, v) :
      EuclideanSpace ℝ (Fin 2) × V →ₗ[ℝ] X)) (by simp [hdim])).2 hsurj, hsurj⟩

end Knot.AlexanderOne
