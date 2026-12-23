/-
Variations of points of the blow-up and of pairs, gauge directions and non-degeneracy.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Hessian

/-!
# Variations on the blow-up and below

Off the boundary the variations tangent to the blow-up at `(a, r, φ)` are the smooth variations of
the pair `(a, r φ)`, and gauge directions correspond to gauge directions.  So a critical point of
the blow-up is non-degenerate exactly when the derivative of the gradient at the monopole below it
is injective modulo gauge.

## Main definition

* `FurtherProofs.MonopoleKnot.liftTangent e c h`: the tangent vector of the blow-up over `h`.

## Main results

* `FurtherProofs.MonopoleKnot.isNondegenerate_iff`: non-degeneracy on the blow-up and below.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- Gauge directions on the blow-up lie over gauge directions of pairs. -/
theorem pushTangent_gaugeDirection (c : BlownUp Y) (f : Y → ℝ) :
    pushTangent c (gaugeDirection (e := e) he u c f) = orbitDirection he u c.blowDown f := by
  refine Prod.ext rfl (funext fun y => ?_)
  simp only [pushTangent, gaugeDirection, orbitDirection, BlownUp.blowDown, zero_smul, zero_add,
    Pi.smul_apply, spinorSMul_smul, smul_comm c.radius]

variable [MeasurableSpace Y] [BorelSpace Y]

/-- A spinor is orthogonal to its multiple by `i`. -/
theorem inner_spinorSMul_I {n : Fin 3 → ℝ} (ψ : ℍ[ℝ]) :
    ⟪ψ, spinorSMul n Complex.I ψ⟫ = 0 := by
  simp [spinorSMul, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- Gauge directions are tangent to the blow-up. -/
theorem integral_inner_gaugeDirection (c : BlownUp Y) (f : Y → ℝ) :
    ∫ y, ⟪c.spinor y, (gaugeDirection (e := e) he u c f).2.2 y⟫ ∂frameVolume e = 0 := by
  simp [gaugeDirection, real_inner_smul_right, inner_spinorSMul_I]

variable (e) in
/-- The tangent vector of the blow-up at `c` over the variation `h` of pairs. -/
def liftTangent (c : BlownUp Y) (h : MonopoleFloer.Field Y) : Tangent Y :=
  let t := ∫ y, ⟪c.spinor y, h.2 y⟫ ∂frameVolume e
  (h.1, t, c.radius⁻¹ • (h.2 - t • c.spinor))

/-- The variation below the tangent vector over it. -/
theorem pushTangent_liftTangent {c : BlownUp Y} (hr : c.radius ≠ 0) (h : MonopoleFloer.Field Y) :
    pushTangent c (liftTangent e c h) = h := by
  refine Prod.ext rfl ?_
  simp only [pushTangent, liftTangent, smul_inv_smul₀ hr]
  abel

variable [CompactSpace Y]

/-- A tangent vector of the blow-up is the one over the variation below it. -/
theorem liftTangent_pushTangent (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {c : BlownUp Y} (hc : IsConfiguration e c) (hr : c.radius ≠ 0) {v : Tangent Y}
    (hv : Continuous v.2.2) (h0 : ∫ y, ⟪c.spinor y, v.2.2 y⟫ ∂frameVolume e = 0) :
    liftTangent e c (pushTangent c v) = v := by
  have h1 : ∫ y, ⟪c.spinor y, (pushTangent c v).2 y⟫ ∂frameVolume e = v.2.1 := by
    have i1 : Integrable (fun y => ‖c.spinor y‖ ^ 2) (frameVolume e) :=
      integrable_frameVolume he (hc.1.2.continuous.norm.pow 2)
    have i2 : Integrable (fun y => ⟪c.spinor y, v.2.2 y⟫) (frameVolume e) :=
      integrable_frameVolume he (hc.1.2.continuous.inner hv)
    have h2 : ∀ y, ⟪c.spinor y, (pushTangent c v).2 y⟫ =
        v.2.1 * ‖c.spinor y‖ ^ 2 + c.radius * ⟪c.spinor y, v.2.2 y⟫ := fun y => by
      simp [pushTangent, inner_add_right, real_inner_smul_right]
    simp_rw [h2]
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      hc.2.2, h0]
    ring
  refine Prod.ext rfl (Prod.ext h1 ?_)
  simp only [liftTangent, h1]
  simp [pushTangent, hr]

/-- The vector over a smooth variation is tangent to the blow-up. -/
theorem isTangent_liftTangent (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {c : BlownUp Y} (hc : IsConfiguration e c) {h : MonopoleFloer.Field Y} (hh : IsSmoothField h) :
    IsTangent e c (liftTangent e c h) := by
  set t := ∫ y, ⟪c.spinor y, h.2 y⟫ ∂frameVolume e with ht
  refine ⟨⟨hh.1, (c.radius⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
    (hh.2.sub ((t • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2))⟩, ?_⟩
  have i1 : Integrable (fun y => ‖c.spinor y‖ ^ 2) (frameVolume e) :=
    integrable_frameVolume he (hc.1.2.continuous.norm.pow 2)
  have i2 : Integrable (fun y => ⟪c.spinor y, h.2 y⟫) (frameVolume e) :=
    integrable_frameVolume he (hc.1.2.continuous.inner hh.2.continuous)
  simp only [liftTangent, ← ht, Pi.smul_apply, Pi.sub_apply, real_inner_smul_right,
    inner_sub_right, real_inner_self_eq_norm_sq]
  rw [integral_const_mul, integral_sub i2 (i1.const_mul _), integral_const_mul, hc.2.2, ← ht]
  ring

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hq : IsSmoothMap q)

include hn hq in
/-- **Non-degeneracy on the blow-up and below.**  A critical point off the boundary is
non-degenerate exactly when a variation of the pair below it, whose image under the derivative of
the gradient is a gauge direction, is a gauge direction. -/
theorem isNondegenerate_iff {c : BlownUp Y} (hc : IsCriticalPoint he u q c) (hr : c.radius ≠ 0) :
    IsNondegenerate he u q c ↔ ∀ h, IsSmoothField h →
      (∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
        fieldDerivative (gradient he u q) ![h] c.blowDown = orbitDirection he u c.blowDown f) →
      ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ h = orbitDirection he u c.blowDown f := by
  have hpush : ∀ v : Tangent Y, IsTangent e c v → pushTangent c (hessian he u q c v) =
      fieldDerivative (gradient he u q) ![pushTangent c v] c.blowDown := fun v hv => by
    rw [← pushTangent_hessian hn hq hc.1.1 hr hv.1, hc.2]
    simp
  have hgc : ∀ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      Continuous (gaugeDirection (e := e) he u c f).2.2 := fun f hf =>
    hf.continuous.smul (contMDiff_spinorSMul hn contMDiff_const hc.1.1.2).continuous
  have hlift : ∀ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      liftTangent e c (orbitDirection he u c.blowDown f) = gaugeDirection (e := e) he u c f :=
    fun f hf => by
      rw [← pushTangent_gaugeDirection, liftTangent_pushTangent he hc.1 hr (hgc f hf)
        (integral_inner_gaugeDirection c f)]
  constructor
  · rintro ⟨-, hnd⟩ h hh ⟨f, hf, hfh⟩
    have hv := isTangent_liftTangent he hc.1 hh
    have h1 := hpush _ hv
    rw [pushTangent_liftTangent hr, hfh] at h1
    have h2 : hessian he u q c (liftTangent e c h) = gaugeDirection (e := e) he u c f := by
      rw [← hlift f hf, ← h1]
      refine (liftTangent_pushTangent he hc.1 hr
        (isSmoothField_hessian hn hq hc.1.1 hr hv.1).2.continuous ?_).symm
      rw [integral_inner_hessian hn hq hc.1.1 hr hv.1 hc.1.2.2 hv.2]
      have h0 := (blownGradient_eq_zero_iff hr hc.1.1.2).1 hc.2
      have hS : ∀ y, spinorGradient he u q c y = 0 := fun y => by
        have h2 := gradient_blowDown_snd (he := he) (u := u) (q := q) hr hc.1.1.2 y
        rw [h0] at h2
        exact (smul_eq_zero.1 h2.symm).resolve_left hr
      simp [hS]
    obtain ⟨f', hf', h3⟩ := hnd _ hv ⟨f, hf, h2⟩
    exact ⟨f', hf', by rw [← pushTangent_gaugeDirection, ← h3, pushTangent_liftTangent hr]⟩
  · intro hnd
    refine ⟨hc, fun v hv => ?_⟩
    rintro ⟨f, hf, hfv⟩
    obtain ⟨f', hf', h2⟩ := hnd (pushTangent c v) (isSmoothField_pushTangent hc.1.1 hv.1)
      ⟨f, hf, by rw [← hpush v hv, hfv, pushTangent_gaugeDirection]⟩
    exact ⟨f', hf', by
      rw [← liftTangent_pushTangent he hc.1 hr hv.1.2.continuous hv.2, h2, hlift f' hf']⟩

end FurtherProofs.MonopoleKnot
