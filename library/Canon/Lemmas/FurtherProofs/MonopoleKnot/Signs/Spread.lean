/-
The extended operator of a critical point of the blow-up and that of the monopole below it.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Tangent
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Operator

/-!
# The operator of a critical point and the monopole below it

An extended variation at a point `c = (a, r, φ)` of the blow-up holds a tangent vector of the
blow-up, and so a variation of the pair `(a, r φ)`.  Off the boundary this carries the extended
operator of `c` to the extended Hessian at the pair below it, up to a term of rank one and one that
vanishes at critical points.

## Main definition

* `FurtherProofs.MonopoleKnot.spread e c w`: the extended variation of pairs below `w`.

## Main results

* `FurtherProofs.MonopoleKnot.spread_extendedHessian_add`: the two operators.
* `FurtherProofs.MonopoleKnot.spread_extendedHessian`: the case of a critical point.
-/

open scoped Manifold ContDiff RealInnerProductSpace Quaternion
open Set Manifold MeasureTheory MonopoleFloer
open SeibergWitten (direction spinorSMul spinorSMul_smul)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  [MeasurableSpace Y] [BorelSpace Y]

variable (e) in
/-- The extended variation `(ξ, b, t φ + r (Φ - t φ))`, `t = ⟨φ, Φ⟩`, of pairs below the extended
variation `(ξ, b, Φ)` at the point `c = (a, r, φ)` of the blow-up. -/
def spread (c : BlownUp Y) (w : Extended Y) : Extended Y :=
  (w.1, pushTangent c (toTangent e c w.2))

variable [CompactSpace Y] {c : BlownUp Y}

/-- A smooth pair holds a tangent vector of the blow-up. -/
theorem isTangent_toTangent (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hc : IsConfiguration e c) {h : MonopoleFloer.Field Y} (hh : IsSmoothField h) :
    IsTangent e c (toTangent e c h) := by
  set t := ∫ y, ⟪c.spinor y, h.2 y⟫ ∂frameVolume e with ht
  refine ⟨⟨hh.1, hh.2.sub ((t • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2)⟩, ?_⟩
  have i1 : Integrable (fun y => ‖c.spinor y‖ ^ 2) (frameVolume e) :=
    integrable_frameVolume he (hc.1.2.continuous.norm.pow 2)
  have i2 : Integrable (fun y => ⟪c.spinor y, h.2 y⟫) (frameVolume e) :=
    integrable_frameVolume he (hc.1.2.continuous.inner hh.2.continuous)
  simp only [toTangent, ← ht, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
  rw [integral_sub i2 (i1.const_mul _), integral_const_mul, hc.2.2, ← ht]
  ring

/-- **The operator of a point of the blow-up** off the boundary lies over the extended Hessian at
the pair below it, up to a term of rank one and the derivative of `spread` along the gradient. -/
theorem spread_extendedHessian_add (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hq : IsSmoothMap q) (hc : IsConfiguration e c) (hr : c.radius ≠ 0) {w : Extended Y}
    (hw : IsSmoothExtended w) : spread e c (extendedHessian he u q c w) + (0, 0,
        (blownGradient he u q c).2.1 • (toTangent e c w.2).2.2 + (1 - c.radius) •
          ((toTangent e c w.2).2.1 • (blownGradient he u q c).2.2 +
            (∫ y, ⟪(blownGradient he u q c).2.2 y, w.2.2 y⟫ ∂frameVolume e) • c.spinor)) =
      pairHessian he u q c.blowDown (spread e c w) + (fun y => ‖c.spinor y‖ ^ 2 * ∫ z,
        ⟪spinorSMul (direction he u z) Complex.I (c.spinor z), w.2.2 z⟫ ∂frameVolume e, 0) := by
  have hv := isTangent_toTangent he hc hw.2
  set v := toTangent e c w.2 with hvw
  set g := gaugeDirection (e := e) he u c w.1 with hg
  set X := (blownGradient he u q c).2.2 with hX
  set H := hessian he u q c v with hHH
  have hH := isSmoothField_hessian hn hq hc.1 hr hv.1
  have cφ : Continuous c.spinor := hc.1.2.continuous
  have cη : Continuous v.2.2 := hv.1.2.continuous
  have cH : Continuous H.2.2 := hH.2.continuous
  have cg : Continuous g.2.2 :=
    hw.1.continuous.smul (contMDiff_spinorSMul hn contMDiff_const hc.1.2).continuous
  have cX : Continuous X :=
    (contMDiff_spinorGradient hn hq hc.1 hr).continuous.sub (cφ.const_smul (rate he u q c))
  -- the `L²` product of continuous spinors
  set J : (Y → ℍ[ℝ]) → (Y → ℍ[ℝ]) → ℝ := fun a b => ∫ y, ⟪a y, b y⟫ ∂frameVolume e with hJ
  have add : ∀ {a b b' : Y → ℍ[ℝ]}, Continuous a → Continuous b → Continuous b' →
      J a (b + b') = J a b + J a b' := fun ha hb hb' => by
    simp only [hJ, Pi.add_apply, inner_add_right]
    exact integral_add (integrable_frameVolume he (ha.inner hb))
      (integrable_frameVolume he (ha.inner hb'))
  have smul : ∀ (a b : Y → ℍ[ℝ]) (t : ℝ), J a (t • b) = t * J a b := fun a b t => by
    simp only [hJ, Pi.smul_apply, real_inner_smul_right, integral_const_mul]
  have comm : ∀ a b : Y → ℍ[ℝ], J a b = J b a := fun a b => by simp only [hJ, real_inner_comm]
  have h1 : J c.spinor c.spinor = 1 := by
    simpa only [hJ, real_inner_self_eq_norm_sq] using hc.2.2
  have hS : spinorGradient he u q c = X + rate he u q c • c.spinor := (sub_add_cancel _ _).symm
  have hw' : w.2.2 = v.2.2 + v.2.1 • c.spinor := (sub_add_cancel _ _).symm
  have hφX : J c.spinor X = 0 := by
    have h3 : rate he u q c = J c.spinor (spinorGradient he u q c) := rfl
    rw [hS, add cφ cX (cφ.const_smul _), smul, h1, mul_one] at h3
    linarith
  have hφη : J c.spinor v.2.2 = 0 := hv.2
  have hs : J c.spinor (extendedHessian he u q c w).2.2 = H.2.1 - J X w.2.2 := by
    have h3 : (extendedHessian he u q c w).2.2 =
      H.2.2 + g.2.2 + (H.2.1 + 0) • c.spinor + v.2.1 • X := rfl
    have h4 : J c.spinor H.2.2 = -J v.2.2 (spinorGradient he u q c) :=
      integral_inner_hessian hn hq hc.1 hr hv.1 hc.2.2 hv.2
    have h5 : J c.spinor g.2.2 = 0 := integral_inner_gaugeDirection _ _
    rw [h3, add cφ ((cH.add cg).add (cφ.const_smul _)) (cX.const_smul _),
      add cφ (cH.add cg) (cφ.const_smul _), add cφ cH cg, smul, smul, h1, hφX, h4, h5, hS,
      add cη cX (cφ.const_smul _), smul, comm _ c.spinor, hφη, hw', add cX cη (cφ.const_smul _),
      smul, comm X, comm X, hφX]
    ring
  have h2 := pushTangent_hessian hn hq hc.1 hr hv.1
  refine Prod.ext (funext fun y => ?_) ?_
  · have h3 : ⟪spinorSMul (direction he u y) Complex.I (c.spinor y), c.spinor y⟫ = 0 := by
      rw [real_inner_comm, inner_spinorSMul_I]
    simp only [spread, extendedHessian, gaugeFixing, pairHessian, orbitAdjoint, pushTangent,
      toTangent, BlownUp.blowDown, Prod.fst_add, Pi.add_apply, Pi.smul_apply, spinorSMul_smul,
      inner_add_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h3,
      Pi.zero_apply]
    ring
  · have h3 : (pairHessian he u q c.blowDown (spread e c w)).2 = pushTangent c H +
        (0, (blownGradient he u q c).2.1 • v.2.2 + v.2.1 • X) + pushTangent c g := by
      rw [h2, pushTangent_gaugeDirection]
      rfl
    rw [Prod.snd_add, Prod.snd_add, h3, add_zero]
    have h4 : (spread e c (extendedHessian he u q c w)).2 = (H.1 + g.1,
        J c.spinor (extendedHessian he u q c w).2.2 • c.spinor + c.radius •
          ((extendedHessian he u q c w).2.2 -
            J c.spinor (extendedHessian he u q c w).2.2 • c.spinor)) := rfl
    have h5 : (extendedHessian he u q c w).2.2 =
      H.2.2 + g.2.2 + (H.2.1 + 0) • c.spinor + v.2.1 • X := rfl
    have h6 : g.2.1 = 0 := rfl
    rw [h4, hs, h5]
    refine Prod.ext ?_ ?_
    · simp [pushTangent]
    · simp only [pushTangent, Prod.snd_add, h6]
      module

/-- **The operator of a critical point** off the boundary lies over the extended Hessian at the
monopole below it, up to a term of rank one. -/
theorem spread_extendedHessian (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hq : IsSmoothMap q) (hc : IsCriticalPoint he u q c) (hr : c.radius ≠ 0) {w : Extended Y}
    (hw : IsSmoothExtended w) : spread e c (extendedHessian he u q c w) =
      pairHessian he u q c.blowDown (spread e c w) + (fun y => ‖c.spinor y‖ ^ 2 * ∫ z,
        ⟪spinorSMul (direction he u z) Complex.I (c.spinor z), w.2.2 z⟫ ∂frameVolume e, 0) := by
  rw [← spread_extendedHessian_add hn hq hc.1 hr hw, hc.2]
  simp

end FurtherProofs.MonopoleKnot
