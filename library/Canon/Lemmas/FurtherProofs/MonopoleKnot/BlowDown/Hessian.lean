/-
The derivative of the gradient on the blow-up and of the gradient of pairs.
-/
import Canon.Lemmas.Analysis.ParametricManifoldIntegral
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Families
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Points

/-!
# The derivative of the gradient, on the blow-up and below

Off the boundary the derivative `v = (b, t, η) ↦ (b, t φ + r η)` of the map `(a, r, φ) ↦ (a, r φ)`
carries the derivative of the vector field on the blow-up to that of the gradient of pairs, up to a
term that vanishes at critical points.  So a critical point is non-degenerate exactly when the
monopole below it is.

## Main definition

* `FurtherProofs.MonopoleKnot.pushTangent c v`: the variation of pairs below `v`.

## Main results

* `FurtherProofs.MonopoleKnot.pushTangent_hessian`: the two derivatives.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The variation `(b, t φ + r η)` of pairs below the variation `(b, t, η)` of a point of the
blow-up. -/
def pushTangent {Y : Type*} (c : BlownUp Y) (v : Tangent Y) : MonopoleFloer.Field Y :=
  (v.1, v.2.1 • c.spinor + c.radius • v.2.2)

/-- The point moved by zero. -/
@[simp]
theorem move_zero {Y : Type*} (c : BlownUp Y) (v : Tangent Y) : c.move 0 v = c :=
  BlownUp.ext (by simp [BlownUp.move]) (by simp [BlownUp.move]) (by simp [BlownUp.move])

/-- The pair below a moved point of the blow-up. -/
theorem blowDown_move {Y : Type*} (c : BlownUp Y) (s : ℝ) (v : Tangent Y) :
    (c.move s v).blowDown =
      c.blowDown + s • pushTangent c v + s ^ 2 • (0, v.2.1 • v.2.2) := by
  refine Prod.ext ?_ ?_
  · simp [BlownUp.blowDown, BlownUp.move, pushTangent]
  · simp only [BlownUp.blowDown, BlownUp.move, pushTangent, BlownUp.radius_mk, BlownUp.spinor_mk,
      Prod.snd_add, Prod.smul_snd]
    module

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The variation below a smooth variation is smooth. -/
theorem isSmoothField_pushTangent {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor))
    {v : Tangent Y} (hv : IsSmoothField (v.1, v.2.2)) : IsSmoothField (pushTangent c v) :=
  ⟨hv.1, ((v.2.1 • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2).add
    ((c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hv.2)⟩

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Off the boundary the vector field on the blow-up lies over the gradient. -/
theorem pushTangent_blownGradient {c : BlownUp Y} (hr : c.radius ≠ 0)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c.spinor) :
    pushTangent c (blownGradient he u q c) = gradient he u q c.blowDown := by
  refine Prod.ext rfl (funext fun y => ?_)
  rw [gradient_blowDown_snd hr hφ]
  simp only [pushTangent, blownGradient, Pi.add_apply, Pi.smul_apply]
  module

variable [CompactSpace Y]

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hq : IsSmoothMap q)
  {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) (hr : c.radius ≠ 0) {v : Tangent Y}
  (hv : IsSmoothField (v.1, v.2.2))

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
include hc hv in
/-- The pairs below a moved point of the blow-up form a smooth family. -/
theorem isSmoothFamily_blowDown_move : IsSmoothFamily fun s : ℝ => (c.move s v).blowDown := by
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => p.1 := contMDiff_fst
  exact ⟨(hc.1.comp contMDiff_snd).add (hs.smul (hv.1.comp contMDiff_snd)),
    ((contMDiff_const.add (hs.mul contMDiff_const)).smul
      ((hc.2.comp contMDiff_snd).add (hs.smul (hv.2.comp contMDiff_snd))))⟩

include hn hq hc hr hv in
/-- The rate depends smoothly on a point that moves off the boundary. -/
theorem differentiableAt_rate_move :
    DifferentiableAt ℝ (fun s : ℝ => rate he u q (c.move s v)) 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  set U : Set ℝ := {s | c.radius + s * v.2.1 ≠ 0} with hU
  have hUo : IsOpen U := isOpen_ne_fun (by fun_prop) continuous_const
  have h0 : (0 : ℝ) ∈ U := by simpa [hU] using hr
  have hG := (isSmoothMap_gradient hn hq).isSmoothFamily (isSmoothFamily_blowDown_move hc hv)
  set f : ℝ × Y → ℝ := fun p => ⟪c.spinor p.2 + p.1 • v.2.2 p.2,
    (c.radius + p.1 * v.2.1)⁻¹ • (gradient he u q (c.move p.1 v).blowDown).2 p.2⟫ with hf
  have hfs : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ f (U ×ˢ univ) := by
    have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => p.1 := contMDiff_fst
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun p : ℝ × Y => c.spinor p.2 + p.1 • v.2.2 p.2 :=
      (hc.2.comp contMDiff_snd).add (hs.smul (hv.2.comp contMDiff_snd))
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × Y => (c.radius + p.1 * v.2.1)⁻¹) (U ×ˢ univ) :=
      (contMDiff_const.add (hs.mul contMDiff_const)).contMDiffOn.inv₀ fun p hp => hp.1
    exact (contDiff_inner (𝕜 := ℝ) (E := ℍ[ℝ]) (n := ∞)).contMDiff.comp_contMDiffOn
      (h1.contMDiffOn.prodMk_space (h2.smul hG.2.contMDiffOn))
  have key := ParametricManifoldIntegral.contDiffOn_integral (μ := frameVolume e) (w := fun _ => 1)
    hUo continuous_const hfs
  refine ((key.contDiffAt (hUo.mem_nhds h0)).differentiableAt (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [hUo.mem_nhds h0] with s hs
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (c.move s v).spinor :=
    hc.2.add ((s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hv.2)
  simp only [hf, gradient_blowDown_snd (c := c.move s v) hs hφ, one_smul]
  rw [show (c.move s v).radius = c.radius + s * v.2.1 from rfl, inv_smul_smul₀ hs]
  rfl

include hn hq hc hr hv in
/-- **The derivative of the gradient below the one on the blow-up**, off the boundary. -/
theorem pushTangent_hessian :
    pushTangent c (hessian he u q c v) +
        (0, (blownGradient he u q c).2.1 • v.2.2 + v.2.1 • (blownGradient he u q c).2.2) =
      fieldDerivative (gradient he u q) ![pushTangent c v] c.blowDown := by
  have hx : IsSmoothField c.blowDown :=
    ⟨hc.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2⟩
  have hk : IsSmoothField ((0, v.2.1 • v.2.2) : MonopoleFloer.Field Y) :=
    ⟨contMDiff_const, (v.2.1 • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hv.2⟩
  have key := hasDerivAt_apply_curve (isSmoothMap_gradient hn hq) hx
    (isSmoothField_pushTangent hc hv) hk
  simp only [← blowDown_move] at key
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
  · have h1 : HasDerivAt (fun s : ℝ => (gradient he u q (c.move s v).blowDown).1 y k) _ 0 :=
      hasDerivAt_pi.1 (key y).1 k
    simpa [pushTangent, hessian, blownGradient] using h1.deriv
  · have hr0 : HasDerivAt (fun s : ℝ => (c.move s v).radius) v.2.1 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add c.radius).congr_deriv (one_mul _)
    have hφ0 : HasDerivAt (fun s : ℝ => (c.move s v).spinor y) (v.2.2 y) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (v.2.2 y)).const_add (c.spinor y)).congr_deriv
        (one_smul ℝ _)
    have hrate := differentiableAt_rate_move hn hq hc hr hv
    have hne : ∀ᶠ s in 𝓝 (0 : ℝ), (c.move s v).radius ≠ 0 :=
      hr0.continuousAt.eventually_ne (by simpa [BlownUp.move] using hr)
    have hφ : ∀ s : ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (c.move s v).spinor := fun s =>
      hc.2.add ((s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hv.2)
    have hS : DifferentiableAt ℝ (fun s : ℝ => spinorGradient he u q (c.move s v) y) 0 := by
      refine ((hr0.differentiableAt.inv hne.self_of_nhds).smul
        (key y).2.differentiableAt).congr_of_eventuallyEq ?_
      filter_upwards [hne] with s hs
      simp only [Pi.smul_apply', Pi.inv_apply, gradient_blowDown_snd hs (hφ s), inv_smul_smul₀ hs]
    have hX₂ : HasDerivAt (fun s : ℝ => (blownGradient he u q (c.move s v)).2.1)
        (hessian he u q c v).2.1 0 := (hrate.mul hr0.differentiableAt).hasDerivAt
    have hX₃ : HasDerivAt (fun s : ℝ => (blownGradient he u q (c.move s v)).2.2 y)
        ((hessian he u q c v).2.2 y) 0 := (hS.sub (hrate.smul hφ0.differentiableAt)).hasDerivAt
    have h1 := ((hX₂.smul hφ0).add (hr0.smul hX₃)).congr_of_eventuallyEq
      (f₁ := fun s => (gradient he u q (c.move s v).blowDown).2 y) ?_
    · rw [(key y).2.unique h1, move_zero]
      simp only [pushTangent, Prod.snd_add, Pi.add_apply, Pi.smul_apply]
      abel
    · filter_upwards [hne] with s hs
      rw [← pushTangent_blownGradient hs (hφ s)]
      rfl

include hn hq hc hr hv in
/-- The radial part of the derivative of the vector field is the derivative of
`∫ ⟨φ, D_A (r φ)⟩`. -/
theorem hessian_radius :
    (hessian he u q c v).2.1 = ∫ y, (⟪v.2.2 y, (gradient he u q c.blowDown).2 y⟫ +
      ⟪c.spinor y, (fieldDerivative (gradient he u q) ![pushTangent c v] c.blowDown).2 y⟫)
        ∂frameVolume e := by
  have hx : IsSmoothField c.blowDown :=
    ⟨hc.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2⟩
  have hk : IsSmoothField ((0, v.2.1 • v.2.2) : MonopoleFloer.Field Y) :=
    ⟨contMDiff_const, (v.2.1 • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hv.2⟩
  have key := hasDerivAt_apply_curve (isSmoothMap_gradient hn hq) hx
    (isSmoothField_pushTangent hc hv) hk
  simp only [← blowDown_move] at key
  have hG := (isSmoothMap_gradient hn hq).isSmoothFamily (isSmoothFamily_blowDown_move hc hv)
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => p.1 := contMDiff_fst
  set f : ℝ × Y → ℝ := fun p =>
    ⟪(c.move p.1 v).spinor p.2, (gradient he u q (c.move p.1 v).blowDown).2 p.2⟫ with hf
  have hfs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ f :=
    (contDiff_inner (𝕜 := ℝ) (E := ℍ[ℝ]) (n := ∞)).contMDiff.comp
      (((hc.2.comp contMDiff_snd).add (hs.smul (hv.2.comp contMDiff_snd))).prodMk_space hG.2)
  have hne : ∀ᶠ s in 𝓝 (0 : ℝ), (c.move s v).radius ≠ 0 :=
    ContinuousAt.eventually_ne (by simp only [BlownUp.move, BlownUp.radius_mk]; fun_prop)
      (by simpa using hr)
  have hφ : ∀ s : ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (c.move s v).spinor := fun s =>
    hc.2.add ((s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hv.2)
  have h3 : (fun s : ℝ => (blownGradient he u q (c.move s v)).2.1) =ᶠ[𝓝 0]
      fun s => ∫ y, f (s, y) ∂frameVolume e := by
    filter_upwards [hne] with s hs
    show (∫ y, _ ∂frameVolume e) * (c.move s v).radius = _
    rw [mul_comm, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hf, gradient_blowDown_snd hs (hφ s), real_inner_smul_right]
  refine (((hasDerivAt_integral he hfs 0).congr_of_eventuallyEq h3).deriv).trans
    (integral_congr_ae (ae_of_all _ fun y => ?_))
  have hφ0 : HasDerivAt (fun s : ℝ => (c.move s v).spinor y) (v.2.2 y) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (v.2.2 y)).const_add (c.spinor y)).congr_deriv
      (one_smul ℝ _)
  have h4 := (hφ0.inner ℝ (key y).2).deriv
  rw [move_zero, add_comm] at h4
  exact h4

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
include hn hq hc hr in
/-- Off the boundary the spinor part of the gradient on the blow-up is smooth. -/
theorem contMDiff_spinorGradient : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (spinorGradient he u q c) := by
  have hx : IsSmoothField c.blowDown :=
    ⟨hc.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2⟩
  refine ((c.radius⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
    (isSmoothField_apply (isSmoothMap_gradient hn hq) hx).2).congr fun y => ?_
  simp only [Function.comp_apply, gradient_blowDown_snd hr hc.2]
  simp [smul_smul, hr]

include hn hq hc hr hv in
/-- The derivative of the vector field along a smooth variation is smooth, off the boundary. -/
theorem isSmoothField_hessian :
    IsSmoothField ((hessian he u q c v).1, (hessian he u q c v).2.2) := by
  have hx : IsSmoothField c.blowDown :=
    ⟨hc.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2⟩
  have hD := isSmoothField_fieldDerivative (isSmoothMap_gradient hn hq) hx
    (isSmoothField_pushTangent hc hv)
  have key := pushTangent_hessian hn hq hc hr hv
  have hsmul : ∀ (t : ℝ) {f : Y → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => t • f y := fun t f hf =>
    (t • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hf
  refine ⟨hD.1.congr fun y => ?_, (hsmul c.radius⁻¹ (((hD.2.sub
    (hsmul (hessian he u q c v).2.1 hc.2)).sub (hsmul (blownGradient he u q c).2.1 hv.2)).sub
      (hsmul v.2.1 ((contMDiff_spinorGradient hn hq hc hr).sub
        (hsmul (rate he u q c) hc.2))))).congr fun y => ?_⟩
  · rw [← key]
    simp [pushTangent]
  · rw [← key]
    simp only [pushTangent, blownGradient, Prod.snd_add, Pi.add_apply, Pi.smul_apply]
    rw [eq_inv_smul_iff₀ hr]
    module

include hn hq hc hr hv in
/-- The derivative of the vector field on the blow-up moves with the unit sphere of spinors. -/
theorem integral_inner_hessian (h1 : ∫ y, ‖c.spinor y‖ ^ 2 ∂frameVolume e = 1)
    (h0 : ∫ y, ⟪c.spinor y, v.2.2 y⟫ ∂frameVolume e = 0) :
    ∫ y, ⟪c.spinor y, (hessian he u q c v).2.2 y⟫ ∂frameVolume e =
      -∫ y, ⟪v.2.2 y, spinorGradient he u q c y⟫ ∂frameVolume e := by
  have hx : IsSmoothField c.blowDown :=
    ⟨hc.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2⟩
  have hD := (isSmoothField_fieldDerivative (isSmoothMap_gradient hn hq) hx
    (isSmoothField_pushTangent hc hv)).2.continuous
  have hS := (contMDiff_spinorGradient hn hq hc hr).continuous
  have hφ := hc.2.continuous
  have hη := hv.2.continuous
  have key := fun y => congrFun (congrArg Prod.snd (pushTangent_hessian hn hq hc hr hv)) y
  set D := (fieldDerivative (gradient he u q) ![pushTangent c v] c.blowDown).2
  set H := hessian he u q c v
  have i1 : Integrable (fun y => ⟪c.spinor y, D y⟫) (frameVolume e) :=
    integrable_frameVolume he (hφ.inner hD)
  have i2 : Integrable (fun y => ‖c.spinor y‖ ^ 2) (frameVolume e) :=
    integrable_frameVolume he (hφ.norm.pow 2)
  have i3 : Integrable (fun y => ⟪c.spinor y, v.2.2 y⟫) (frameVolume e) :=
    integrable_frameVolume he (hφ.inner hη)
  have i4 : Integrable (fun y => ⟪c.spinor y, spinorGradient he u q c y⟫) (frameVolume e) :=
    integrable_frameVolume he (hφ.inner hS)
  have i5 : Integrable (fun y => ⟪v.2.2 y, spinorGradient he u q c y⟫) (frameVolume e) :=
    integrable_frameVolume he (hη.inner hS)
  have hrad : H.2.1 = c.radius * ∫ y, ⟪v.2.2 y, spinorGradient he u q c y⟫ ∂frameVolume e +
      ∫ y, ⟪c.spinor y, D y⟫ ∂frameVolume e := by
    rw [← integral_const_mul, ← integral_add (i5.const_mul _) i1]
    refine (hessian_radius hn hq hc hr hv).trans (integral_congr_ae (ae_of_all _ fun y => ?_))
    simp only [gradient_blowDown_snd hr hc.2, real_inner_smul_right, D]
  have hp : ∀ y, c.radius * ⟪c.spinor y, H.2.2 y⟫ = ⟪c.spinor y, D y⟫ - H.2.1 * ‖c.spinor y‖ ^ 2 -
      (blownGradient he u q c).2.1 * ⟪c.spinor y, v.2.2 y⟫ - v.2.1 *
        (⟪c.spinor y, spinorGradient he u q c y⟫ - rate he u q c * ‖c.spinor y‖ ^ 2) := fun y => by
    rw [← key y]
    simp only [pushTangent, blownGradient, Prod.snd_add, Pi.add_apply, Pi.smul_apply,
      inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have j1 : Integrable (fun y => ⟪c.spinor y, D y⟫ - H.2.1 * ‖c.spinor y‖ ^ 2) (frameVolume e) :=
    i1.sub (i2.const_mul _)
  have j2 : Integrable (fun y => ⟪c.spinor y, D y⟫ - H.2.1 * ‖c.spinor y‖ ^ 2 -
      (blownGradient he u q c).2.1 * ⟪c.spinor y, v.2.2 y⟫) (frameVolume e) :=
    j1.sub (i3.const_mul _)
  have j3 : Integrable (fun y => ⟪c.spinor y, spinorGradient he u q c y⟫ -
      rate he u q c * ‖c.spinor y‖ ^ 2) (frameVolume e) := i4.sub (i2.const_mul _)
  have h2 := integral_congr_ae (μ := frameVolume e) (ae_of_all _ hp)
  rw [integral_const_mul, integral_sub j2 (j3.const_mul _), integral_sub j1 (i3.const_mul _),
    integral_sub i1 (i2.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub i4 (i2.const_mul _), integral_const_mul, h1, h0, hrad] at h2
  refine mul_left_cancel₀ hr (h2.trans ?_)
  simp only [rate]
  ring

end FurtherProofs.MonopoleKnot
