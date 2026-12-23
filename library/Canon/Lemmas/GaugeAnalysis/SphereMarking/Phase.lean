/-
Rotations about one axis by the phase of a complex number, and their quaternions.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Canon.Lemmas.TopologicalTheories.Excision.CircleModel

/-!
# Phases and rotations about the first axis

The phase of a non-zero complex number is a point of the circle and acts by a rotation about the
first axis.  Its rotation depends smoothly on the number and turns at the rate of the imaginary
part of the logarithmic derivative.  On either of two slit circles there is a continuous square
root, which gives a quaternion over the rotation.

## Main definitions

* `GaugeAnalysis.SphereMarking.phase`, `turn`, `axisSpin`, `root`.

## Main results

* `GaugeAnalysis.SphereMarking.hasDerivAt_turn_phase`: the rate of turning.
* `GaugeAnalysis.SphereMarking.liftsRotation_axisSpin`: a square root lifts the rotation.
-/

noncomputable section

namespace GaugeAnalysis.SphereMarking

open scoped ContDiff Quaternion ComplexConjugate Topology
open Filter Set InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision.CircleModel (halfAngle halfAngle_re halfAngle_imI halfAngle_imJ
  halfAngle_imK liftsRotation_halfAngle)

/-- The phase of a complex number. -/
def phase (u : ℂ) : Circle := Circle.exp u.arg

/-- It is the number divided by its size. -/
theorem coe_phase {u : ℂ} (hu : u ≠ 0) : (phase u : ℂ) = u / (‖u‖ : ℂ) := by
  rw [eq_div_iff (by simpa using hu), phase, Circle.coe_exp, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I u

/-- Phases multiply. -/
theorem phase_mul {u w : ℂ} (hu : u ≠ 0) (hw : w ≠ 0) : phase (u * w) = phase u * phase w := by
  refine Circle.ext ?_
  rw [Circle.coe_mul, coe_phase (mul_ne_zero hu hw), coe_phase hu, coe_phase hw, norm_mul]
  push_cast
  ring

/-- A positive number has the phase one. -/
theorem phase_ofReal {r : ℝ} (hr : 0 < r) : phase r = 1 := by
  rw [phase, Complex.arg_ofReal_of_nonneg hr.le, Circle.exp_zero]

/-- The conjugate has the inverse phase. -/
theorem phase_conj {u : ℂ} (hu : u ≠ 0) : phase (conj u) = (phase u)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← phase_mul (by simpa using hu) hu, mul_comm, Complex.mul_conj]
  exact phase_ofReal (Complex.normSq_pos.2 hu)

/-- The rotation about the first axis by a point of the circle. -/
def turn (z : Circle) : End3 :=
  ofMatrix (Matrix.diagonal ![1, 0, 0]) + (z : ℂ).re • ofMatrix (Matrix.diagonal ![0, 1, 1]) +
    (z : ℂ).im • generator

/-- It is the rotation by an angle of the point. -/
theorem turn_exp (t : ℝ) : turn (Circle.exp t) = rotation t := by
  rw [turn, rotation_eq, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The unit gives the identity. -/
theorem turn_one : turn 1 = 1 := by rw [← Circle.exp_zero, turn_exp, rotation_zero]

/-- Turns multiply. -/
theorem turn_mul (z w : Circle) : turn (z * w) = turn z * turn w := by
  rw [← Circle.exp_arg z, ← Circle.exp_arg w, ← Circle.exp_add, turn_exp, turn_exp, turn_exp,
    rotation_add]

/-- They are rotations. -/
theorem isRotation_turn (z : Circle) : IsRotation (turn z) := by
  obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
  rw [turn_exp]
  exact isRotation_rotation t

/-- They commute with the generator. -/
theorem generator_turn (z : Circle) : generator * turn z = turn z * generator := by
  rw [← Circle.exp_arg z, turn_exp, generator_rotation]

/-- The rotation by the phase as a formula in the number. -/
theorem turn_phase {u : ℂ} (hu : u ≠ 0) :
    turn (phase u) = ofMatrix (Matrix.diagonal ![1, 0, 0]) +
      (u.re / ‖u‖) • ofMatrix (Matrix.diagonal ![0, 1, 1]) + (u.im / ‖u‖) • generator := by
  rw [turn, coe_phase hu]
  simp [Complex.div_ofReal_re, Complex.div_ofReal_im]

/-- The rotation by the phase of a smooth function without zero is smooth. -/
theorem contDiffOn_turn_phase {n : ℕ} {u : Coord n → ℂ} {U : Set (Coord n)}
    (hu : ContDiffOn ℝ ∞ u U) (h0 : ∀ x ∈ U, u x ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => turn (phase (u x))) U := by
  have hn : ContDiffOn ℝ ∞ (fun x => ‖u x‖) U := hu.norm ℝ h0
  refine ContDiffOn.congr ?_ fun x hx => turn_phase (h0 x hx)
  exact ((contDiffOn_const.add (((Complex.reCLM.contDiff.comp_contDiffOn hu).div hn
    fun x hx => by simpa using h0 x hx).smul contDiffOn_const)).add
      (((Complex.imCLM.contDiff.comp_contDiffOn hu).div hn
        fun x hx => by simpa using h0 x hx).smul contDiffOn_const))

/-- **The rate of turning** of the rotation by the phase. -/
theorem hasDerivAt_turn_phase {u : ℝ → ℂ} {u' : ℂ} {t : ℝ} (hu : HasDerivAt u u' t)
    (h0 : u t ≠ 0) : HasDerivAt (fun s => turn (phase (u s)))
      (((conj (u t) * u').im / Complex.normSq (u t)) • (generator * turn (phase (u t)))) t := by
  have hq : HasDerivAt (fun s => u s / u t) (u' / u t) t := hu.div_const _
  have h1 : u t / u t ∈ Complex.slitPlane := by rw [div_self h0]; exact Complex.one_mem_slitPlane
  have hlog : HasDerivAt (fun s => Complex.log (u s / u t)) (u' / u t) t :=
    (hq.clog_real h1).congr_deriv (by rw [div_self h0, div_one])
  have hθ : HasDerivAt (fun s => (Complex.log (u s / u t)).im + (u t).arg) (u' / u t).im t :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog).add_const _
  have hd := (hasDerivAt_rotation _).scomp t hθ
  have e : (fun s => turn (phase (u s))) =ᶠ[𝓝 t]
      fun s => rotation ((Complex.log (u s / u t)).im + (u t).arg) := by
    filter_upwards [hu.continuousAt.eventually_ne h0] with s hs
    rw [Complex.log_im, ← turn_exp, Circle.exp_add]
    change turn (phase (u s)) = turn (phase (u s / u t) * phase (u t))
    rw [← phase_mul (div_ne_zero hs h0) h0, div_mul_cancel₀ _ h0]
  refine (hd.congr_of_eventuallyEq e).congr_deriv ?_
  have e0 : (Complex.log (u t / u t)).im + (u t).arg = (u t).arg := by simp [div_self h0]
  rw [e0, ← turn_exp]
  congr 1
  rw [Complex.div_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The quaternion of a point of the circle. -/
def axisSpin (z : Circle) : ℍ[ℝ] := ⟨(z : ℂ).re, (z : ℂ).im, 0, 0⟩

/-- Its components. -/
theorem axisSpin_components (z : Circle) : (axisSpin z).re = (z : ℂ).re ∧
    (axisSpin z).imI = (z : ℂ).im ∧ (axisSpin z).imJ = 0 ∧ (axisSpin z).imK = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The quaternions multiply. -/
theorem axisSpin_mul (z w : Circle) : axisSpin (z * w) = axisSpin z * axisSpin w := by
  obtain ⟨a0, a1, a2, a3⟩ := axisSpin_components z
  obtain ⟨b0, b1, b2, b3⟩ := axisSpin_components w
  obtain ⟨c0, c1, c2, c3⟩ := axisSpin_components (z * w)
  ext <;> simp [a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, Circle.coe_mul]

/-- They depend continuously on the point. -/
theorem continuous_axisSpin : Continuous axisSpin := by
  have : axisSpin = fun z : Circle => (z : ℂ).re • (1 : ℍ[ℝ]) + (z : ℂ).im • unitI := by
    funext z
    ext <;> simp [axisSpin, unitI_re, unitI_imI, unitI_imJ, unitI_imK]
  rw [this]
  fun_prop

/-- A square root lifts the rotation. -/
theorem liftsRotation_axisSpin (z : Circle) : LiftsRotation (axisSpin z) (turn (z * z)) := by
  obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
  rw [← Circle.exp_add, turn_exp]
  have e : axisSpin (Circle.exp t) = halfAngle (t + t) := by
    ext <;> simp [axisSpin, halfAngle_re, halfAngle_imI, halfAngle_imJ, halfAngle_imK,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [e]
  exact liftsRotation_halfAngle _

/-- The circle slit at `-1`, and at `1`. -/
def slitCircle (b : Bool) : Set Circle :=
  {z | (if b then (z : ℂ) else -(z : ℂ)) ∈ Complex.slitPlane}

/-- A square root on the slit circle. -/
def root (b : Bool) (z : Circle) : Circle :=
  if b then Circle.exp ((z : ℂ).arg / 2)
  else Circle.exp (Real.pi / 2) * Circle.exp ((-(z : ℂ)).arg / 2)

/-- It is a square root. -/
theorem root_mul_self (b : Bool) (z : Circle) : root b z * root b z = z := by
  refine Circle.ext ?_
  cases b
  · simp only [root, Bool.false_eq_true, if_false, Circle.coe_mul, Circle.coe_exp]
    have h := Complex.norm_mul_exp_arg_mul_I (-(z : ℂ))
    rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at h
    rw [show Complex.exp (↑(Real.pi / 2) * Complex.I) = Complex.I by
      push_cast; exact Complex.exp_pi_div_two_mul_I]
    have h2 : Complex.exp (↑((-(z : ℂ)).arg / 2) * Complex.I) ^ 2 =
        Complex.exp (↑(-(z : ℂ)).arg * Complex.I) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    linear_combination (Complex.exp (↑((-(z : ℂ)).arg / 2) * Complex.I) ^ 2) * Complex.I_sq -
      h - h2
  · simp only [root, if_true]
    rw [← Circle.exp_add, add_halves, Circle.exp_arg]

/-- The slit circles are open. -/
theorem isOpen_slitCircle (b : Bool) : IsOpen (slitCircle b) :=
  Complex.isOpen_slitPlane.preimage (by cases b <;> simp <;> fun_prop)

/-- They cover the circle. -/
theorem exists_mem_slitCircle (z : Circle) : ∃ b, z ∈ slitCircle b := by
  by_cases h : (z : ℂ) ∈ Complex.slitPlane
  · exact ⟨true, h⟩
  · refine ⟨false, show -(z : ℂ) ∈ Complex.slitPlane from ?_⟩
    simp only [Complex.mem_slitPlane_iff, not_or, not_not, not_lt] at h ⊢
    refine Or.inl ?_
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply, h.2] at this
    simp
    nlinarith [h.1]

/-- On its slit circle the root is continuous. -/
theorem continuousOn_root (b : Bool) : ContinuousOn (root b) (slitCircle b) := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  cases b
  · exact continuousAt_const.mul (Circle.exp.continuous.continuousAt.comp
      (((Complex.continuousAt_arg (x := -(z : ℂ)) hz).comp
        (f := fun w : Circle => -(w : ℂ)) (by fun_prop)).div_const _))
  · exact Circle.exp.continuous.continuousAt.comp
      (((Complex.continuousAt_arg (x := (z : ℂ)) hz).comp
        (f := fun w : Circle => (w : ℂ)) (by fun_prop)).div_const _)

end GaugeAnalysis.SphereMarking

end
