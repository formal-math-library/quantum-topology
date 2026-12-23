/-
The operator of a non-degenerate critical point has no imaginary eigenvalue.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.SliceBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Spread
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Kernel
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.DualEstimate

/-!
# The eigenvalues of the operator of a critical point

The extended operator of a critical point of the blow-up is not symmetric, but similar to the
extended Hessian of the monopole below it plus a positive term of rank one on the functions.  So it
has no imaginary eigenvalue, nor a kernel if the critical point is non-degenerate.

## Main results

* `FurtherProofs.MonopoleKnot.eq_zero_of_pairHessian_add`,
  `FurtherProofs.MonopoleKnot.eq_zero_of_extendedHessian`: there is no imaginary eigenvalue.
-/

open scoped Manifold ContDiff RealInnerProductSpace Quaternion
open Set Manifold MeasureTheory MonopoleFloer
open SeibergWitten (direction spinorSMul spinorSMul_smul contMDiff_direction
  direction_sq_add_sq_add_sq)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  [MeasurableSpace Y] [BorelSpace Y]

/-- The scalar product of a multiple. -/
theorem fieldInner_smul_left (a : ℝ) (h k : MonopoleFloer.Field Y) :
    fieldInner e (a • h) k = a * fieldInner e h k := by
  rw [fieldInner, fieldInner, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, real_inner_smul_left, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]
  ring

/-- The variation of pairs below a multiple. -/
theorem spread_smul (c : BlownUp Y) (a : ℝ) (w : Extended Y) :
    spread e c (a • w) = a • spread e c w := by
  have h : ∫ y, ⟪c.spinor y, (a • w).2.2 y⟫ ∂frameVolume e =
      a * ∫ y, ⟪c.spinor y, w.2.2 y⟫ ∂frameVolume e := by
    simp only [Prod.smul_snd, Pi.smul_apply, real_inner_smul_right, integral_const_mul]
  refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
  simp only [spread, pushTangent, toTangent, h]
  simp only [Prod.smul_snd, Pi.smul_apply, Pi.add_apply]
  module

variable [CompactSpace Y] {c : BlownUp Y}

/-- Different variations of the blow-up lie over different variations of pairs. -/
theorem eq_zero_of_spread_eq_zero
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hc : IsConfiguration e c)
    (hr : c.radius ≠ 0) {w : Extended Y} (hw : IsSmoothExtended w) (h : spread e c w = 0) :
    w = 0 := by
  have hv := isTangent_toTangent he hc hw.2
  have h1 := liftTangent_pushTangent he hc hr hv.1.2.continuous hv.2
  have h2 : pushTangent c (toTangent e c w.2) = 0 := congrArg Prod.snd h
  have h3 : toTangent e c w.2 = 0 := by
    rw [← h1, h2]
    simp [liftTangent]
  have h4 : ∫ y, ⟪c.spinor y, w.2.2 y⟫ ∂frameVolume e = 0 := congrArg (fun v => v.2.1) h3
  have h6 : w.1 = 0 := congrArg (fun z : Extended Y => z.1) h
  have h7 : w.2.1 = 0 := congrArg (fun v : Tangent Y => v.1) h3
  refine Prod.ext h6 (Prod.ext h7 (funext fun y => ?_))
  have h5 : w.2.2 y - (∫ y, ⟪c.spinor y, w.2.2 y⟫ ∂frameVolume e) • c.spinor y = 0 :=
    congrFun (congrArg (fun v => v.2.2) h3) y
  simpa [h4] using h5

variable [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

/-- The total divergence of a variation of the pair below a point. -/
private theorem integral_orbitAdjoint (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hc : IsConfiguration e c) {h : MonopoleFloer.Field Y} (hh : IsSmoothField h) :
    ∫ y, orbitAdjoint he u c.blowDown h y ∂frameVolume e =
      c.radius * ∫ y, ⟪spinorSMul (direction he u y) Complex.I (c.spinor y), h.2 y⟫
        ∂frameVolume e := by
  have hx : IsSmoothField c.blowDown :=
    ⟨hc.1.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2⟩
  have h1 := fieldInner_orbitDirection (he := he) hn hx hh (contMDiff_const (c := (1 : ℝ)))
  simp only [one_mul] at h1
  refine h1.symm.trans ?_
  rw [fieldInner, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h2 (k : Fin 3) : frameDeriv e k (fun _ => (1 : ℝ)) y = 0 :=
    DFunLike.congr_fun mfderiv_const _
  simp only [orbitDirection, h2, BlownUp.blowDown, Pi.smul_apply, spinorSMul_smul,
    real_inner_smul_left]
  simp

omit [CompactSpace Y] [T2Space Y] in
/-- The component of the variation below `w` in the direction of the constant changes of phase. -/
private theorem integral_inner_spread (w : Extended Y) :
    ∫ y, ⟪spinorSMul (direction he u y) Complex.I (c.spinor y), (spread e c w).2.2 y⟫
      ∂frameVolume e = c.radius * ∫ y, ⟪spinorSMul (direction he u y) Complex.I (c.spinor y),
        w.2.2 y⟫ ∂frameVolume e := by
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h : ⟪spinorSMul (direction he u y) Complex.I (c.spinor y), c.spinor y⟫ = 0 := by
    rw [real_inner_comm, inner_spinorSMul_I]
  simp only [spread, pushTangent, toTangent, Pi.add_apply, Pi.smul_apply, inner_add_right,
    inner_sub_right, real_inner_smul_right, h]
  ring

include hu hu0 hq

/-- The function of an eigenvector is zero. -/
private theorem eq_zero_of_fieldDerivative_add [PreconnectedSpace Y] (hc : IsConfiguration e c)
    (hr : c.radius ≠ 0) (hx : IsMonopole he u q c.blowDown) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {h k : MonopoleFloer.Field Y} (hh : IsSmoothField h)
    (hk : IsSmoothField k) {μ κ : ℝ}
    (h1 : ∀ y, orbitAdjoint he u c.blowDown k y + κ * ‖c.spinor y‖ ^ 2 = μ * f y)
    (h2 : 0 ≤ κ * ∫ y, orbitAdjoint he u c.blowDown k y ∂frameVolume e)
    (h3 : fieldDerivative (gradient he u q) ![h] c.blowDown +
      orbitDirection he u c.blowDown f = -μ • k) : f = 0 := by
  have hn := contMDiff_direction he u hu hu0
  have hS {g : Y → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) :=
    isSmoothField_orbitDirection (he := he) hg hn hx.smooth
  have key {g : Y → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) :
      fieldInner e (orbitDirection he u c.blowDown f) (orbitDirection he u c.blowDown g) =
        -μ * ∫ y, g y * orbitAdjoint he u c.blowDown k y ∂frameVolume e := by
    have h4 := fieldInner_add_left he (isSmoothField_fieldDerivative
      (isSmoothMap_gradient hn hq.smooth) hx.smooth hh) (hS hf) (hS hg)
    rw [h3, hx.fieldInner_fieldDerivative_orbitDirection hu hu0 hq hh hg, zero_add,
      fieldInner_smul_left, fieldInner_comm, fieldInner_orbitDirection hn hx.smooth hk hg] at h4
    exact h4.symm
  set m := ∫ y, f y * ‖c.spinor y‖ ^ 2 ∂frameVolume e with hm
  have h5 : c.radius ^ 2 * m = -μ * ∫ y, orbitAdjoint he u c.blowDown k y ∂frameVolume e := by
    have h6 := key (contMDiff_const (c := (1 : ℝ)))
    simp only [one_mul] at h6
    rw [← h6, hm, fieldInner, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h7 (i : Fin 3) : frameDeriv e i (fun _ => (1 : ℝ)) y = 0 :=
      DFunLike.congr_fun mfderiv_const _
    simp only [orbitDirection, h7, BlownUp.blowDown, Pi.smul_apply, spinorSMul_smul,
      real_inner_smul_left, real_inner_smul_right,
      inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) Complex.norm_I,
      real_inner_self_eq_norm_sq]
    simp
    ring
  have i1 : Integrable (fun y => f y ^ 2) (frameVolume e) :=
    integrable_frameVolume he (hf.continuous.pow 2)
  have i2 : Integrable (fun y => f y * ‖c.spinor y‖ ^ 2) (frameVolume e) :=
    integrable_frameVolume he (hf.continuous.mul (hc.1.2.continuous.norm.pow 2))
  have h6 : ∫ y, f y * orbitAdjoint he u c.blowDown k y ∂frameVolume e =
      μ * ∫ y, f y ^ 2 ∂frameVolume e - κ * m := by
    rw [hm, ← integral_const_mul, ← integral_const_mul, ← integral_sub (i1.const_mul _)
      (i2.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [eq_sub_of_add_eq (h1 y)]
    ring
  have h7 : 0 ≤ ∫ y, f y ^ 2 ∂frameVolume e := integral_nonneg fun y => sq_nonneg _
  have h8 : μ * (κ * m) ≤ 0 := nonpos_of_mul_nonpos_right (a := c.radius ^ 2)
    (by nlinarith [mul_nonneg (sq_nonneg μ) h2, congrArg (μ * κ * ·) h5]) (by positivity)
  refine eq_zero_of_orbitDirection_eq_zero hu0 hx.spinor_ne_zero hf
    (eq_zero_of_fieldInner_self he (hS hf) ((fieldInner_self_nonneg _ e).antisymm' ?_))
  rw [key hf, h6]
  nlinarith [mul_nonneg (sq_nonneg μ) h7]

/-- **The extended Hessian of a non-degenerate monopole**, plus a non-negative term of rank one on
the functions, has no imaginary eigenvalue. -/
theorem eq_zero_of_pairHessian_add [ConnectedSpace Y] (hc : IsCriticalPoint he u q c)
    (hr : c.radius ≠ 0) (hN : IsNondegenerate he u q c) {s : ℝ} (hs : 0 ≤ s) {w w' : Extended Y}
    (hw : IsSmoothExtended w) (hw' : IsSmoothExtended w') {μ : ℝ}
    (h : pairHessian he u q c.blowDown w + (fun y => s * (∫ z, ⟪spinorSMul (direction he u z)
      Complex.I (c.spinor z), w.2.2 z⟫ ∂frameVolume e) * ‖c.spinor y‖ ^ 2, 0) = -μ • w')
    (h' : pairHessian he u q c.blowDown w' + (fun y => s * (∫ z, ⟪spinorSMul (direction he u z)
      Complex.I (c.spinor z), w'.2.2 z⟫ ∂frameVolume e) * ‖c.spinor y‖ ^ 2, 0) = μ • w) :
    w = 0 ∧ w' = 0 := by
  have hn := contMDiff_direction he u hu hu0
  have hx := (isCriticalPoint_iff hc.1 hr).1 hc
  have hr0 : 0 < c.radius := hc.1.2.1.lt_of_ne' hr
  have hg := isSmoothMap_gradient (he := he) hn hq.smooth
  have hS {z : Extended Y} (hz : IsSmoothExtended z) :
      0 ≤ s * (∫ y, ⟪spinorSMul (direction he u y) Complex.I (c.spinor y), z.2.2 y⟫
        ∂frameVolume e) * ∫ y, orbitAdjoint he u c.blowDown z.2 y ∂frameVolume e := by
    rw [integral_orbitAdjoint hn hc.1 hz.2]
    nlinarith [mul_nonneg (mul_nonneg hs hr0.le) (sq_nonneg (∫ y, ⟪spinorSMul (direction he u y)
      Complex.I (c.spinor y), z.2.2 y⟫ ∂frameVolume e))]
  have h1 (y : Y) := congrFun (congrArg Prod.fst h) y
  have h3 (y : Y) := congrFun (congrArg Prod.fst h') y
  have h2 := congrArg Prod.snd h
  have h4 := congrArg Prod.snd h'
  simp only [pairHessian, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_zero, Prod.smul_fst,
    Prod.smul_snd, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4
  have h5 : w.1 = 0 :=
    eq_zero_of_fieldDerivative_add hu hu0 hq hc.1 hr hx hw.1 hw.2 hw'.2 h3 (hS hw') h2
  have h6 : w'.1 = 0 := eq_zero_of_fieldDerivative_add hu hu0 hq hc.1 hr hx hw'.1 hw'.2 hw.2
    h1 (hS hw) (by rwa [neg_neg])
  rw [h5, orbitDirection_zero, add_zero] at h2
  rw [h6, orbitDirection_zero, add_zero] at h4
  suffices h7 : w.2 = 0 ∧ w'.2 = 0 from ⟨Prod.ext h5 h7.1, Prod.ext h6 h7.2⟩
  by_cases hμ : μ = 0
  · subst hμ
    have hK {z : Extended Y} (hz : IsSmoothExtended z)
        (h1 : ∀ y, orbitAdjoint he u c.blowDown z.2 y + s * (∫ y, ⟪spinorSMul (direction he u y)
          Complex.I (c.spinor y), z.2.2 y⟫ ∂frameVolume e) * ‖c.spinor y‖ ^ 2 = 0)
        (h2 : fieldDerivative (gradient he u q) ![z.2] c.blowDown = 0) : z.2 = 0 := by
      have h8 := integral_orbitAdjoint (he := he) hn hc.1 hz.2
      set κ := ∫ y, ⟪spinorSMul (direction he u y) Complex.I (c.spinor y), z.2.2 y⟫ ∂frameVolume e
      have h9 : κ = 0 := by
        have h10 := integral_congr_ae (μ := frameVolume e) (ae_of_all _ fun y =>
          eq_neg_of_add_eq_zero_left (h1 y))
        rw [h8, integral_neg, integral_const_mul, hc.1.2.2, mul_one] at h10
        have h11 : (c.radius + s) * κ = 0 := by linear_combination h10
        exact (mul_eq_zero.1 h11).resolve_left (by positivity)
      obtain ⟨f, hf, hf'⟩ := (isNondegenerate_iff hn hq.smooth hc hr).1 hN _ hz.2
        ⟨0, contMDiff_const, by rw [h2, orbitDirection_zero]⟩
      refine eq_zero_of_fieldInner_self he hz.2 ?_
      nth_rw 1 [hf']
      rw [fieldInner_orbitDirection hn hx.smooth hz.2 hf]
      simp only [h9, mul_zero, zero_mul, add_zero] at h1
      simp [h1]
    exact ⟨hK hw (by simpa using h1) (by simpa using h2), hK hw' (by simpa using h3)
      (by simpa using h4)⟩
  · obtain ⟨L, hL⟩ := exists_isGradientOf_gradient hu hu0 hq
    have h8 := hL.fieldInner_fieldDerivative he hg hx.smooth hw.2 hw'.2
    rw [h2, h4, fieldInner_smul_left, fieldInner_smul_left] at h8
    have h9 : fieldInner e w.2 w.2 + fieldInner e w'.2 w'.2 = 0 :=
      (mul_eq_zero.1 (by linear_combination -h8 : μ * _ = 0)).resolve_left hμ
    obtain ⟨h10, h11⟩ := (add_eq_zero_iff_of_nonneg (fieldInner_self_nonneg _ e)
      (fieldInner_self_nonneg _ e)).1 h9
    exact ⟨eq_zero_of_fieldInner_self he hw.2 h10, eq_zero_of_fieldInner_self he hw'.2 h11⟩

/-- **The operator of a non-degenerate critical point has no imaginary eigenvalue.** -/
theorem eq_zero_of_extendedHessian [ConnectedSpace Y] (hc : IsCriticalPoint he u q c)
    (hr : c.radius ≠ 0) (hN : IsNondegenerate he u q c) {w w' : Extended Y}
    (hw : IsSmoothExtended w) (hw' : IsSmoothExtended w') {μ : ℝ}
    (h : extendedHessian he u q c w = -μ • w') (h' : extendedHessian he u q c w' = μ • w) :
    w = 0 ∧ w' = 0 := by
  have hs {z : Extended Y} (hz : IsSmoothExtended z) : IsSmoothExtended (spread e c z) :=
    ⟨hz.1, isSmoothField_pushTangent hc.1.1 (isTangent_toTangent he hc.1 hz.2).1⟩
  have key {z z' : Extended Y} (hz : IsSmoothExtended z) {ν : ℝ}
      (h : extendedHessian he u q c z = ν • z') : pairHessian he u q c.blowDown (spread e c z) +
        (fun y => c.radius⁻¹ * (∫ y, ⟪spinorSMul (direction he u y) Complex.I (c.spinor y),
          (spread e c z).2.2 y⟫ ∂frameVolume e) * ‖c.spinor y‖ ^ 2, 0) = ν • spread e c z' := by
    rw [integral_inner_spread, inv_mul_cancel_left₀ hr, ← spread_smul, ← h,
      spread_extendedHessian (contMDiff_direction he u hu hu0) hq.smooth hc hr hz]
    simp only [mul_comm]
  obtain ⟨h1, h2⟩ := eq_zero_of_pairHessian_add hu hu0 hq hc hr hN (inv_nonneg.2 hc.1.2.1) (hs hw)
    (hs hw') (key hw h) (key hw' h')
  exact ⟨eq_zero_of_spread_eq_zero he hc.1 hr hw h1, eq_zero_of_spread_eq_zero he hc.1 hr hw' h2⟩

end FurtherProofs.MonopoleKnot
