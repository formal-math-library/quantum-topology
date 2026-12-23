/-
Critical points of monopole Floer theory off the boundary of the blow-up are monopoles.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Gauge
import Canon.MonopoleFloer.CriticalPoint

/-!
# Critical points and monopoles

Off the boundary the blow-up is the space of pairs `(a, Φ)` with `Φ` not zero.  There the critical
points of the perturbed functional are its *monopoles*, the smooth zeros of the gradient with a
spinor that is not zero, and gauge equivalence is the same on both sides.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsStationary he u q x`: a zero of the gradient.
* `FurtherProofs.MonopoleKnot.IsMonopole he u q x`: a zero of the gradient with a spinor.
* `FurtherProofs.MonopoleKnot.blowUp e x`: the point of the blow-up over the pair `x`.

## Main results

* `FurtherProofs.MonopoleKnot.isCriticalPoint_iff`: critical points lie over monopoles.
* `FurtherProofs.MonopoleKnot.areGaugeEquivalent_iff`: gauge equivalence.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)

/-- A *stationary pair* of the perturbed functional: a smooth pair where the gradient vanishes. -/
structure IsStationary (x : MonopoleFloer.Field Y) : Prop where
  smooth : IsSmoothField x
  gradient_eq_zero : gradient he u q x = 0

/-- A *monopole* of the perturbed functional: a stationary pair with a spinor that is not zero. -/
structure IsMonopole (x : MonopoleFloer.Field Y) : Prop extends IsStationary he u q x where
  spinor_ne_zero : x.2 ≠ 0

variable {he u q}

/-- The pair below a gauge transform. -/
theorem blowDown_gauge (g : Y → ℂ) (c : BlownUp Y) :
    (c.gauge (e := e) he u g).blowDown = gaugeField he u g c.blowDown := by
  refine Prod.ext rfl (funext fun y => ?_)
  simp only [BlownUp.blowDown, BlownUp.gauge, gaugeField, BlownUp.radius_mk, BlownUp.spinor_mk,
    Pi.smul_apply, spinorSMul_smul]

/-- The Dirac operator is homogeneous. -/
theorem diracOperator_smul (a : Y → Fin 3 → ℝ) (r : ℝ) {φ : Y → ℍ[ℝ]}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (y : Y) :
    diracOperator he u a (r • φ) y = r • diracOperator he u a φ y := by
  have h : (fun i => frameDeriv e i (r • φ) y) = r • fun i => frameDeriv e i φ y :=
    funext fun i => frameDeriv_clm_apply e i (r • ContinuousLinearMap.id ℝ ℍ[ℝ])
      (hφ.mdifferentiableAt (by simp))
  simp only [diracOperator, h, Pi.smul_apply, dirac_smul, smul_neg]

/-- Off the boundary the spinor part of the gradient below a point is a multiple of the one on the
blow-up. -/
theorem gradient_blowDown_snd {c : BlownUp Y} (hr : c.radius ≠ 0)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c.spinor) (y : Y) :
    (gradient he u q c.blowDown).2 y = c.radius • spinorGradient he u q c y := by
  simp only [gradient, BlownUp.blowDown, diracOperator_smul _ _ hφ, spinorGradient,
    blownPerturbation, ne_eq, hr, not_false_eq_true, if_true, smul_add, smul_smul,
    mul_inv_cancel₀ hr, one_smul]

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **Critical points off the boundary lie over the zeros of the gradient.** -/
theorem blownGradient_eq_zero_iff {c : BlownUp Y} (hr : c.radius ≠ 0)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c.spinor) :
    blownGradient he u q c = 0 ↔ gradient he u q c.blowDown = 0 := by
  have h0 : (gradient he u q c.blowDown).2 = 0 ↔ ∀ y, spinorGradient he u q c y = 0 := by
    simp only [funext_iff, gradient_blowDown_snd hr hφ, Pi.zero_apply, smul_eq_zero_iff_right hr]
  refine ⟨fun h => Prod.ext (congrArg (fun v : Tangent Y => v.1) h) (h0.2 fun y => ?_),
    fun h => ?_⟩
  · have h1 : rate he u q c = 0 :=
      (mul_eq_zero.1 (congrArg (fun v : Tangent Y => v.2.1) h)).resolve_right hr
    have h2 := congrFun (congrArg (fun v : Tangent Y => v.2.2) h) y
    simpa [blownGradient, h1] using h2
  · have h1 := h0.1 (congrArg Prod.snd h)
    have h2 : rate he u q c = 0 := by simp [rate, h1]
    have h3 : (gradient he u q c.blowDown).1 = 0 := congrArg Prod.fst h
    exact Prod.ext h3 (Prod.ext (by simp [blownGradient, h2])
      (funext fun y => by simp [blownGradient, h1, h2]))

/-- The spinor of a point of the blow-up is not zero. -/
theorem spinor_ne_zero {c : BlownUp Y} (hc : IsConfiguration e c) : c.spinor ≠ 0 := fun h => by
  simpa [h] using hc.2.2

/-- **The critical points off the boundary are the points over monopoles.** -/
theorem isCriticalPoint_iff {c : BlownUp Y} (hc : IsConfiguration e c) (hr : c.radius ≠ 0) :
    IsCriticalPoint he u q c ↔ IsMonopole he u q c.blowDown := by
  rw [IsCriticalPoint, and_iff_right hc, blownGradient_eq_zero_iff hr hc.1.2]
  exact ⟨fun h => ⟨⟨⟨hc.1.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2⟩, h⟩,
    smul_ne_zero hr (spinor_ne_zero hc)⟩, fun h => h.gradient_eq_zero⟩

variable (e) in
/-- The point of the blow-up over the pair `x`: the spinor is divided by its norm. -/
def blowUp (x : MonopoleFloer.Field Y) : BlownUp Y :=
  ⟨x.1, √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e), (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e))⁻¹ • x.2⟩

/-- The norm of the spinor below a point of the blow-up is its radius. -/
theorem sqrt_integral_blowDown {c : BlownUp Y} (hc : IsConfiguration e c) :
    √(∫ y, ‖c.blowDown.2 y‖ ^ 2 ∂frameVolume e) = c.radius := by
  simp only [BlownUp.blowDown, Pi.smul_apply, norm_smul, mul_pow, integral_const_mul, hc.2.2,
    mul_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq hc.2.1]

/-- A point of the blow-up off the boundary is the one over the pair below it. -/
theorem blowUp_blowDown {c : BlownUp Y} (hc : IsConfiguration e c) (hr : c.radius ≠ 0) :
    blowUp e c.blowDown = c := by
  refine BlownUp.ext rfl (sqrt_integral_blowDown hc) ?_
  simp only [blowUp, sqrt_integral_blowDown hc, BlownUp.spinor_mk]
  simp [BlownUp.blowDown, smul_smul, hr]

/-- Gauge transformations commute with the blow-up. -/
theorem blowUp_gaugeField (hu : ∀ y, u y ≠ 0) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    (x : MonopoleFloer.Field Y) :
    blowUp e (gaugeField he u g x) = (blowUp e x).gauge (e := e) he u g := by
  have h : ∀ y, ‖spinorSMul (direction he u y) (g y) (x.2 y)‖ = ‖x.2 y‖ := fun y =>
    norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu y)) (hg.2 y) _
  refine BlownUp.ext rfl ?_ (funext fun y => ?_) <;>
    simp only [blowUp, BlownUp.gauge, BlownUp.radius_mk, BlownUp.spinor_mk, gaugeField, h,
      Pi.smul_apply, spinorSMul_smul]

section Compact

variable [CompactSpace Y] {x : MonopoleFloer.Field Y}

/-- The norm of a smooth spinor that is not zero is positive. -/
theorem integral_norm_sq_pos (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {φ : Y → ℍ[ℝ]} (hφ : Continuous φ) (h0 : φ ≠ 0) : 0 < ∫ y, ‖φ y‖ ^ 2 ∂frameVolume e := by
  have := isOpenPosMeasure_frameVolume he
  have hc : Continuous fun y => ‖φ y‖ ^ 2 := hφ.norm.pow 2
  refine (integral_nonneg fun y => sq_nonneg _).lt_of_ne fun h => h0 (funext fun y => ?_)
  have h1 := (hc.ae_eq_iff_eq (frameVolume e) (continuous_const (y := (0 : ℝ)))).1
    ((integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg _) (integrable_frameVolume he hc)).1
      h.symm)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (congrFun h1 y))

/-- The pair below the point over it. -/
theorem blowDown_blowUp (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hx : IsSmoothField x) (h0 : x.2 ≠ 0) : (blowUp e x).blowDown = x := by
  have h := (Real.sqrt_pos.2 (integral_norm_sq_pos he hx.2.continuous h0)).ne'
  simp [BlownUp.blowDown, blowUp, smul_smul, h]

/-- The point over a pair with non-zero spinor lies on the blow-up and off its boundary. -/
theorem isConfiguration_blowUp (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hx : IsSmoothField x) (h0 : x.2 ≠ 0) :
    IsConfiguration e (blowUp e x) ∧ 0 < (blowUp e x).radius := by
  have h := integral_norm_sq_pos he hx.2.continuous h0
  have h1 := Real.sqrt_pos.2 h
  refine ⟨⟨⟨hx.1, ((√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e))⁻¹ •
    ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hx.2⟩, h1.le, ?_⟩, h1⟩
  simp only [blowUp, BlownUp.spinor_mk, Pi.smul_apply, norm_smul, mul_pow, integral_const_mul,
    norm_inv, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt h.le]
  exact inv_mul_cancel₀ h.ne'

/-- The point over a monopole is critical. -/
theorem IsMonopole.isCriticalPoint (hx : IsMonopole he u q x) :
    IsCriticalPoint he u q (blowUp e x) := by
  have h := isConfiguration_blowUp he hx.smooth hx.spinor_ne_zero
  exact (isCriticalPoint_iff h.1 h.2.ne').2
    (by rwa [blowDown_blowUp he hx.smooth hx.spinor_ne_zero])

end Compact

/-- Off the boundary two points of the blow-up are gauge equivalent when the pairs below are. -/
theorem areGaugeEquivalent_iff (hu : ∀ y, u y ≠ 0) {c c' : BlownUp Y} (hc : IsConfiguration e c)
    (hr : c.radius ≠ 0) (hc' : IsConfiguration e c') (hr' : c'.radius ≠ 0) :
    AreGaugeEquivalent he u c c' ↔
      ∃ g ∈ gaugeGroup Y, c'.blowDown = gaugeField he u g c.blowDown := by
  refine exists_congr fun g => and_congr_right fun hg => ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, blowDown_gauge]
  · rw [← blowUp_blowDown hc' hr', h, blowUp_gaugeField hu hg, blowUp_blowDown hc hr]

end FurtherProofs.MonopoleKnot
