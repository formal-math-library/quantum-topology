import Canon.Lemmas.Geometry.Manifold.CurveOrientation.Directed
import Canon.Lemmas.Geometry.Manifold.CurveParam.CircleArc
import Canon.Lemmas.Topology.ManifoldGraph.Circle
import Canon.Lemmas.Topology.ManifoldGraph.Local
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Orientations of the unit circle of the plane

The unit circle of the complex plane is a curve directed by the field `x ↦ i x` of its tangent
vectors: the velocity `v` of a curve on the circle at the point `x` is the multiple
`(x.re * v.im - x.im * v.re) • i x`, and the coefficient, the angular speed of the curve, is
positive when the curve turns counterclockwise. Hence the circle has the orientation whose charts
turn counterclockwise and the one whose charts turn clockwise. They are opposite to one another,
they differ, and since the circle is connected they are its only orientations. For a point `x`
of the circle the map `t ↦ x e^{it}` is a chart of the counterclockwise orientation.
-/

open Set Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace Manifold

namespace PlaneCircle

/-- In the plane the velocity of a curve is its derivative. -/
theorem velocity_eq_deriv (γ : ℝ → ℂ) (s : ℝ) : velocity 𝓘(ℝ, ℂ) γ s = deriv γ s := by
  rw [velocity, mfderiv_eq_fderiv]
  rfl

/-- The linear form `v ↦ x.re * v.im - x.im * v.re` on the plane. For a point `x` of the unit
circle it reads off the component along `i x` of a vector tangent to the circle at `x`. -/
noncomputable def turn (x : ℂ) : ℂ →ₗ[ℝ] ℝ :=
  x.re • Complex.imLm - x.im • Complex.reLm

/-- The value of the form `turn x`. -/
theorem turn_apply (x v : ℂ) : turn x v = x.re * v.im - x.im * v.re :=
  rfl

/-- The unit circle of the plane is a smooth curve through each of its points. -/
theorem isCurveAt_sphere {x : ℂ} (hx : x ∈ Metric.sphere (0 : ℂ) 1) :
    IsCurveAt 𝓘(ℝ, ℂ) (Metric.sphere (0 : ℂ) 1) x (Ioo (-1) 1) := by
  have hsupp := ManifoldGraph.support_circleGraph 1 one_ne_zero
  rw [abs_one] at hsupp
  have h := (ManifoldGraph.circleGraph 1 one_ne_zero).isCurveAt_of_notMem (x := x)
    (by rw [hsupp]; exact hx) (notMem_empty x)
  have hV : (ManifoldGraph.circleGraph 1 one_ne_zero).V = ∅ := rfl
  rw [hsupp, hV, empty_sdiff, sdiff_empty] at h
  exact h

/-- The velocity `v` at the parameter `s` of a curve which stays on the unit circle near `s` is
the multiple `turn x v • i x` of the vector `i x`, where `x` is the point of the curve at `s`. -/
theorem deriv_eq_turn_smul {γ : ℝ → ℂ} {s : ℝ} (hd : DifferentiableAt ℝ γ s)
    (hγ : ∀ᶠ t in 𝓝 s, ‖γ t‖ = 1) :
    deriv γ s = turn (γ s) (deriv γ s) • (Complex.I * γ s) := by
  have h1 : HasDerivAt (fun t => ‖γ t‖ ^ 2) (2 * ⟪γ s, deriv γ s⟫) s := hd.hasDerivAt.norm_sq
  have h2 : HasDerivAt (fun t => ‖γ t‖ ^ 2) 0 s := by
    refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hγ] with t ht
    rw [ht]
    norm_num
  have h3 := h1.unique h2
  have hs : ‖γ s‖ = 1 := hγ.self_of_nhds
  have hn : (γ s).re ^ 2 + (γ s).im ^ 2 = 1 := by
    have := Complex.sq_norm (γ s)
    rw [hs, Complex.normSq_apply] at this
    linarith
  have hi : (γ s).re * (deriv γ s).re + (γ s).im * (deriv γ s).im = 0 := by
    rw [Complex.inner] at h3
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h3
    linarith
  apply Complex.ext
  · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, turn_apply]
    linear_combination (-(deriv γ s).re) * hn + (γ s).re * hi
  · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, turn_apply]
    linear_combination (-(deriv γ s).im) * hn + (γ s).im * hi

/-- The unit circle of the plane is a curve directed by the field `x ↦ i x` of vectors, read by
the forms `turn x`. -/
theorem isDirected_sphere :
    IsDirected 𝓘(ℝ, ℂ) (Metric.sphere (0 : ℂ) 1) turn fun x => Complex.I * x := by
  refine ⟨fun x hx => isCurveAt_sphere hx, fun γ hγ => ?_⟩
  have hsm : ContDiffOn ℝ ∞ γ (Ioo (-1) 1) := contMDiffOn_iff_contDiffOn.1 hγ.1.1
  have hcd : ContinuousOn (deriv γ) (Ioo (-1) 1) :=
    hsm.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
  refine ⟨fun s hs => ?_, ?_⟩
  · rw [velocity_eq_deriv]
    refine deriv_eq_turn_smul
      ((hsm.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hs)) ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact mem_sphere_zero_iff_norm.1 (hγ.mem ht)
  · have e : (fun s => turn (γ s) (velocity 𝓘(ℝ, ℂ) γ s)) =
        fun s => (γ s).re * (deriv γ s).im - (γ s).im * (deriv γ s).re := by
      funext s
      rw [velocity_eq_deriv, turn_apply]
    rw [e]
    have hc := hsm.continuousOn
    exact ((Complex.continuous_re.comp_continuousOn hc).mul
      (Complex.continuous_im.comp_continuousOn hcd)).sub
      ((Complex.continuous_im.comp_continuousOn hc).mul
        (Complex.continuous_re.comp_continuousOn hcd))

/-- The unit circle of the plane is connected. -/
theorem isConnected_sphere : IsConnected (Metric.sphere (0 : ℂ) 1) :=
  _root_.isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one

/-- The orientation of the unit circle of the plane in the direction of the nonzero number `σ`:
its charts are the local parametrisations of the circle whose angular speed has the sign of `σ`.
For `σ = 1` it is the counterclockwise orientation, for `σ = -1` the clockwise one. -/
noncomputable def dirOrientation (σ : ℝ) (hσ : σ ≠ 0) :
    CurveOrientation 𝓘(ℝ, ℂ) (Metric.sphere (0 : ℂ) 1) :=
  isDirected_sphere.orientation σ hσ

/-- The charts of the orientation of the unit circle in the direction of `σ` are the local
parametrisations `γ` of the circle whose angular speed `γ.re * γ'.im - γ.im * γ'.re` has the
sign of `σ`. -/
theorem mem_charts_dirOrientation {σ : ℝ} {hσ : σ ≠ 0} {γ : ℝ → ℂ} :
    γ ∈ (dirOrientation σ hσ).charts ↔ IsLocalParam 𝓘(ℝ, ℂ) (Metric.sphere (0 : ℂ) 1) γ ∧
      ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < σ * ((γ s).re * (deriv γ s).im - (γ s).im * (deriv γ s).re) := by
  change (_ ∧ ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < σ * turn (γ s) (velocity 𝓘(ℝ, ℂ) γ s)) ↔ _
  simp only [velocity_eq_deriv, turn_apply]

/-- The unit circle of the plane has no orientation besides the counterclockwise and the
clockwise one. -/
theorem eq_dirOrientation_one_or_neg_one
    (o : CurveOrientation 𝓘(ℝ, ℂ) (Metric.sphere (0 : ℂ) 1)) :
    o = dirOrientation 1 one_ne_zero ∨ o = dirOrientation (-1) (neg_ne_zero.2 one_ne_zero) :=
  isDirected_sphere.eq_orientation_one_or_neg_one isConnected_sphere.isPreconnected o

/-- The orientations of the unit circle in the directions of `σ` and of `-σ` differ. -/
theorem dirOrientation_ne_neg {σ : ℝ} (hσ : σ ≠ 0) :
    dirOrientation σ hσ ≠ dirOrientation (-σ) (neg_ne_zero.2 hσ) :=
  isDirected_sphere.orientation_ne_neg isConnected_sphere.nonempty hσ

/-- The opposite of the orientation of the unit circle in the direction of `σ` is the orientation
in the direction of `-σ`. -/
theorem reverse_dirOrientation {σ : ℝ} (hσ : σ ≠ 0) :
    (dirOrientation σ hσ).reverse = dirOrientation (-σ) (neg_ne_zero.2 hσ) :=
  isDirected_sphere.reverse_orientation hσ

/-- The opposite of the clockwise orientation of the unit circle is the counterclockwise one. -/
theorem reverse_dirOrientation_neg_one :
    (dirOrientation (-1) (neg_ne_zero.2 one_ne_zero)).reverse = dirOrientation 1 one_ne_zero := by
  rw [← reverse_dirOrientation one_ne_zero, CurveOrientation.reverse_reverse]

/-- The charts of an orientation of the unit circle all turn counterclockwise exactly when it is
the counterclockwise orientation. -/
theorem forall_turn_pos_iff (o : CurveOrientation 𝓘(ℝ, ℂ) (Metric.sphere (0 : ℂ) 1)) :
    (∀ γ ∈ o.charts, ∀ s ∈ Ioo (-1 : ℝ) 1,
        0 < (γ s).re * (deriv γ s).im - (γ s).im * (deriv γ s).re) ↔
      o = dirOrientation 1 one_ne_zero := by
  rw [dirOrientation, ← isDirected_sphere.forall_speed_pos_iff]
  simp only [velocity_eq_deriv, turn_apply]

/-- The charts of the opposite of an orientation of the unit circle all turn counterclockwise
exactly when those of the orientation do not. -/
theorem forall_turn_pos_reverse_iff (o : CurveOrientation 𝓘(ℝ, ℂ) (Metric.sphere (0 : ℂ) 1)) :
    (∀ γ ∈ o.reverse.charts, ∀ s ∈ Ioo (-1 : ℝ) 1,
        0 < (γ s).re * (deriv γ s).im - (γ s).im * (deriv γ s).re) ↔
      ¬ ∀ γ ∈ o.charts, ∀ s ∈ Ioo (-1 : ℝ) 1,
        0 < (γ s).re * (deriv γ s).im - (γ s).im * (deriv γ s).re := by
  have h := isDirected_sphere.forall_speed_pos_reverse_iff isConnected_sphere.isPreconnected
    isConnected_sphere.nonempty o
  simp only [velocity_eq_deriv, turn_apply] at h
  exact h

/-- For a point `x` of the unit circle the curve `t ↦ x e^{it}` has angular speed `1`. -/
theorem turn_mul_exp {x : ℂ} (hx : ‖x‖ = 1) (s : ℝ) :
    turn (x * Complex.exp (s * Complex.I))
      (velocity 𝓘(ℝ, ℂ) (fun t : ℝ => x * Complex.exp (t * Complex.I)) s) = 1 := by
  have hn : ‖x * Complex.exp (s * Complex.I)‖ = 1 := by
    rw [norm_mul, hx, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h := Complex.sq_norm (x * Complex.exp (s * Complex.I))
  rw [hn, Complex.normSq_apply] at h
  rw [velocity_mul_exp, turn_apply]
  generalize x * Complex.exp (s * Complex.I) = y at h
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  linarith

/-- For a point `x` of the unit circle the map `t ↦ x e^{it}` is a chart of the counterclockwise
orientation of the circle. -/
theorem mul_exp_mem_charts {x : ℂ} (hx : ‖x‖ = 1) :
    (fun t : ℝ => x * Complex.exp (t * Complex.I)) ∈ (dirOrientation 1 one_ne_zero).charts :=
  ⟨isLocalParam_mul_exp hx, fun s _ => by
    change 0 < 1 * turn (x * Complex.exp (s * Complex.I))
      (velocity 𝓘(ℝ, ℂ) (fun t : ℝ => x * Complex.exp (t * Complex.I)) s)
    rw [turn_mul_exp hx]
    norm_num⟩

/-- No map is a chart both of the counterclockwise and of the clockwise orientation of the unit
circle. -/
theorem notMem_charts_neg_one {γ : ℝ → ℂ} (hγ : γ ∈ (dirOrientation 1 one_ne_zero).charts) :
    γ ∉ (dirOrientation (-1) (neg_ne_zero.2 one_ne_zero)).charts := fun hγ' => by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, one_pos⟩
  have h1 := (mem_charts_dirOrientation.1 hγ).2 0 h0
  have h2 := (mem_charts_dirOrientation.1 hγ').2 0 h0
  linarith

end PlaneCircle

end Manifold
