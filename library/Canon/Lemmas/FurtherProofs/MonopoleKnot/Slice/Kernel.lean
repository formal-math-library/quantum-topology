/-
The extended Hessian at a monopole is invertible exactly when the monopole is non-degenerate.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Tangent
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Solvable
import Canon.Lemmas.SeibergWitten.Generic.UniqueContinuation

/-!
# The kernel of the extended Hessian

At a stationary pair on a closed three-manifold the derivative of the gradient vanishes on the
directions of the gauge group and is symmetric.  So the kernel of the extended Hessian consists of
the functions that act trivially on the pair and of the variations in the kernel of this derivative
that are orthogonal to the gauge orbit.  The functional is Morse at the pair if there are no such
variations.  For a monopole on a connected manifold this says that the operator is a bijection of
the smooth sections, and that the monopole is non-degenerate.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsMorseAt he u q x`: the functional is Morse at the pair `x`, which
  may have no spinor.

## Main results

* `FurtherProofs.MonopoleKnot.IsStationary.pairHessian_eq_zero_iff`: the kernel.
* `FurtherProofs.MonopoleKnot.exists_norm_le_sliceOperator`: the operator is bounded below on the
  sections orthogonal to its kernel.
* `FurtherProofs.MonopoleKnot.IsMonopole.isNondegenerate_blowUp_iff`,
  `FurtherProofs.MonopoleKnot.IsMonopole.isMorseAt`: non-degenerate monopoles.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x : MonopoleFloer.Field Y}

/-- Functions that act trivially on a pair with a spinor are zero. -/
theorem eq_zero_of_orbitDirection_eq_zero [PreconnectedSpace Y] (hu0 : ∀ y, u y ≠ 0)
    (hx : x.2 ≠ 0) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (h0 : orbitDirection he u x f = 0) : f = 0 := by
  have hd : ∀ k y, frameDeriv e k f y = 0 := fun k y => by
    have h1 : -2 * frameDeriv e k f y = 0 := congrFun (congrFun (congrArg Prod.fst h0) y) k
    simpa using h1
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hx
  have h1 : f y • spinorSMul (direction he u y) Complex.I (x.2 y) = 0 :=
    congrFun (congrArg Prod.snd h0) y
  have h2 : spinorSMul (direction he u y) Complex.I (x.2 y) ≠ 0 := by
    rw [← norm_ne_zero_iff, SeibergWitten.norm_spinorSMul
      (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)) Complex.norm_I]
    exact norm_ne_zero_iff.2 hy
  funext z
  rw [eq_of_frameDeriv_eq_zero he (hf.mdifferentiable (by simp)) hd z y,
    (smul_eq_zero.1 h1).resolve_right h2, Pi.zero_apply]

/-- The zero function acts trivially. -/
theorem orbitDirection_zero : orbitDirection he u x 0 = 0 :=
  Prod.ext (funext fun y => funext fun k => by
    have h : frameDeriv e k (0 : Y → ℝ) y = 0 := DFunLike.congr_fun mfderiv_const _
    simp [orbitDirection, h]) (funext fun y => zero_smul _ _)

variable (he u q) in
/-- The functional is *Morse at* the pair `x`, which may have no spinor: the pair is stationary, and
the derivative of the gradient vanishes on no variation orthogonal to the gauge orbit. -/
structure IsMorseAt (x : MonopoleFloer.Field Y) : Prop extends IsStationary he u q x where
  eq_zero : ∀ v, IsSmoothField v → orbitAdjoint he u x v = 0 →
    fieldDerivative (gradient he u q) ![v] x = 0 → v = 0

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (ht : IsTame he u q)

include hu hu0 ht

/-- The extended Hessian is bounded below on the sections orthogonal to its kernel. -/
theorem exists_norm_le_sliceOperator (hx : IsSmoothField x) : ∃ C, ∀ v,
    (∀ z, sliceOperator (he := he) (contMDiff_direction he u hu hu0) ht.smooth hx z = 0 →
      ⟪z, v⟫ = 0) →
      ‖v‖ ≤ C * ‖sliceOperator (he := he) (contMDiff_direction he u hu hu0) ht.smooth hx v‖ := by
  obtain ⟨m, hm, hb⟩ := (solvableOperator_sliceOperator ht.smooth hx ht hu hu0
    (contMDiff_direction he u hu hu0)).toRegularOperator.exists_pos_le_norm_sub_orthogonal 0
  refine ⟨m⁻¹, fun v hv => ?_⟩
  have h1 := hb v ((Submodule.mem_orthogonal _ _).2 fun z hz => hv z (by simpa using hz))
  rw [zero_smul, sub_zero] at h1
  rwa [inv_mul_eq_div, le_div_iff₀' hm]

section Stationary

variable (hx : IsStationary he u q x)
include hx

/-- At a stationary pair the derivative of the gradient vanishes along the gauge orbit. -/
theorem IsStationary.fieldDerivative_orbitDirection {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    fieldDerivative (gradient he u q) ![orbitDirection he u x f] x = 0 := by
  rw [fieldDerivative_gradient_orbitDirection hf hu hu0 ht hx.smooth, hx.gradient_eq_zero]
  exact Prod.ext rfl (funext fun y => by simp [spinorSMul])

/-- At a stationary pair the image of the derivative of the gradient is orthogonal to the gauge
orbit. -/
theorem IsStationary.fieldInner_fieldDerivative_orbitDirection {h : MonopoleFloer.Field Y}
    (hh : IsSmoothField h) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    fieldInner e (fieldDerivative (gradient he u q) ![h] x) (orbitDirection he u x f) = 0 := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨L, hL⟩ := exists_isGradientOf_gradient hu hu0 ht
  rw [hL.fieldInner_fieldDerivative he (isSmoothMap_gradient hn ht.smooth) hx.smooth hh
    (isSmoothField_orbitDirection hf hn hx.smooth), hx.fieldDerivative_orbitDirection hu hu0 ht hf]
  simp [fieldInner]

/-- A variation with image on the gauge orbit is in the kernel of the derivative. -/
theorem IsStationary.eq_zero_of_fieldDerivative_add {h : MonopoleFloer.Field Y}
    (hh : IsSmoothField h) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (h0 : fieldDerivative (gradient he u q) ![h] x + orbitDirection he u x f = 0) :
    fieldDerivative (gradient he u q) ![h] x = 0 ∧ orbitDirection he u x f = 0 := by
  have hn := contMDiff_direction he u hu hu0
  have hS := isSmoothField_orbitDirection hf hn hx.smooth
  have h1 := fieldInner_add_left he
    (isSmoothField_fieldDerivative (isSmoothMap_gradient hn ht.smooth) hx.smooth hh) hS hS
  rw [h0, hx.fieldInner_fieldDerivative_orbitDirection hu hu0 ht hh hf, zero_add] at h1
  have h2 := eq_zero_of_fieldInner_self he hS (h1.symm.trans (by simp [fieldInner]))
  exact ⟨by simpa [h2] using h0, h2⟩

/-- **The kernel of the extended Hessian** at a stationary pair. -/
theorem IsStationary.pairHessian_eq_zero_iff {w : Extended Y} (hw : IsSmoothExtended w) :
    pairHessian he u q x w = 0 ↔ orbitDirection he u x w.1 = 0 ∧ orbitAdjoint he u x w.2 = 0 ∧
      fieldDerivative (gradient he u q) ![w.2] x = 0 := by
  refine ⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => Prod.ext h2 ?_⟩
  · obtain ⟨h1, h2⟩ := hx.eq_zero_of_fieldDerivative_add hu hu0 ht hw.2 hw.1 (congrArg Prod.snd h)
    exact ⟨h2, congrArg Prod.fst h, h1⟩
  · rw [pairHessian, h1, h3, add_zero]
    rfl

end Stationary

/-- Where the functional is Morse, the kernel of the extended Hessian is orthogonal to the
variations. -/
theorem IsMorseAt.inner_extendedSection_eq_zero (hx : IsMorseAt he u q x)
    {z : FrameFields he SpinorPair}
    (hz : sliceOperator (contMDiff_direction he u hu hu0) ht.smooth hx.smooth z = 0)
    {h : MonopoleFloer.Field Y} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (extendedSection (0, h))) :
    ⟪z, .mk he (extendedSection (0, h)) hh⟫ = 0 := by
  have hw := isSmoothExtended_symm z.contMDiff
  obtain ⟨-, h1, h2⟩ := (hx.pairHessian_eq_zero_iff hu hu0 ht hw).1
    ((map_eq_zero_iff _ extendedSection.injective).1 (congrArg DFunLike.coe hz))
  have h3 := hx.eq_zero _ hw.2 h1 h2
  rw [FrameFields.inner_def]
  refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans (integral_zero _ _)
  have h4 := inner_extendedSection (extendedSection.symm ⇑z) (0, h) y
  rw [LinearEquiv.apply_symm_apply, h3] at h4
  exact h4.trans (by simp)

section Monopole

variable (hx : IsMonopole he u q x)
include hx

variable [PreconnectedSpace Y]

/-- **Non-degenerate monopoles** are those with invertible extended Hessian. -/
theorem IsMonopole.isNondegenerate_blowUp_iff : IsNondegenerate he u q (blowUp e x) ↔
    Function.Bijective
      (sliceOperator (he := he) (contMDiff_direction he u hu hu0) ht.smooth hx.smooth) := by
  have hn := contMDiff_direction he u hu hu0
  have hg := isSmoothMap_gradient hn ht.smooth
  obtain ⟨L, hL⟩ := exists_isGradientOf_gradient hu hu0 ht
  rw [isNondegenerate_iff hn ht.smooth hx.isCriticalPoint
    (isConfiguration_blowUp he hx.smooth hx.spinor_ne_zero).2.ne',
    blowDown_blowUp he hx.smooth hx.spinor_ne_zero]
  refine ⟨fun hN => ?_, fun hK h hh ⟨f, hf, hf'⟩ => ?_⟩
  · have hinj : ∀ v, sliceOperator hn ht.smooth hx.smooth v = 0 → v = 0 := fun v hv => by
      have hw := isSmoothExtended_symm v.contMDiff
      have h0 : pairHessian he u q x (extendedSection.symm v) = 0 :=
        (map_eq_zero_iff _ extendedSection.injective).1 (congrArg DFunLike.coe hv)
      obtain ⟨h1, h2, h3⟩ := (hx.pairHessian_eq_zero_iff hu hu0 ht hw).1 h0
      obtain ⟨f, hf, hf'⟩ := hN _ hw.2 ⟨0, contMDiff_const, by rw [h3, orbitDirection_zero]⟩
      have h4 := fieldInner_orbitDirection (he := he) hn hx.smooth hw.2 hf
      rw [← hf', h2] at h4
      have h5 := eq_zero_of_fieldInner_self he hw.2 (h4.trans (by simp))
      exact FrameFields.ext' ((map_eq_zero_iff _ extendedSection.symm.injective).1
        (Prod.ext (eq_zero_of_orbitDirection_eq_zero hu0 hx.spinor_ne_zero hw.1 h1) h5))
    exact ⟨(injective_iff_map_eq_zero _).2 hinj, fun w => by
      obtain ⟨v, hv, -⟩ := (solvableOperator_sliceOperator ht.smooth hx.smooth ht hu hu0
        hn).exists_apply_sub_eq 0 (f := w) fun z hz => by
          rw [hinj z (by simpa using hz), inner_zero_right]
      exact ⟨v, by simpa using hv⟩⟩
  · have h5 := hx.fieldInner_fieldDerivative_orbitDirection hu hu0 ht hh hf
    rw [hf'] at h5
    rw [eq_zero_of_fieldInner_self he (isSmoothField_orbitDirection hf hn hx.smooth) h5] at hf'
    obtain ⟨v, hv⟩ := hK.2 ⟨extendedSection (0, h), contMDiff_extendedSection ⟨contMDiff_const, hh⟩⟩
    have hw := isSmoothExtended_symm v.contMDiff
    have h0 : pairHessian he u q x (extendedSection.symm v) = (0, h) :=
      extendedSection.injective (congrArg DFunLike.coe hv)
    set k := (extendedSection.symm v).2 with hk
    have h1 : fieldDerivative (gradient he u q) ![k] x +
      orbitDirection he u x (extendedSection.symm v).1 = h := congrArg Prod.snd h0
    have hD := isSmoothField_fieldDerivative hg hx.smooth hw.2
    have h2 := hg.fieldDerivative_add hx.smooth hD
      (isSmoothField_orbitDirection hw.1 hn hx.smooth)
    rw [h1, hf', hx.fieldDerivative_orbitDirection hu hu0 ht hw.1, add_zero] at h2
    have h3 := hL.fieldInner_fieldDerivative he hg hx.smooth hD hw.2
    rw [← h2] at h3
    have h4 := eq_zero_of_fieldInner_self he hD (h3.symm.trans (by simp [fieldInner]))
    exact ⟨_, hw.1, by rw [← h1, h4, zero_add]⟩

/-- The functional is Morse at the non-degenerate monopoles. -/
theorem IsMonopole.isMorseAt (hN : IsNondegenerate he u q (blowUp e x)) : IsMorseAt he u q x := by
  refine ⟨hx.toIsStationary, fun v hv h1 h2 => ?_⟩
  have hw : IsSmoothExtended ((0 : Y → ℝ), v) := ⟨contMDiff_const, hv⟩
  have h3 : FrameFields.mk he (extendedSection (0, v)) (contMDiff_extendedSection hw) = 0 := by
    refine (injective_iff_map_eq_zero _).1 ((hx.isNondegenerate_blowUp_iff hu hu0 ht).1 hN).1 _
      (FrameFields.ext' ((coe_sliceOperator _ ht.smooth hx.smooth _).trans ?_))
    rw [FrameFields.coe_mk, LinearEquiv.symm_apply_apply,
      (hx.pairHessian_eq_zero_iff hu hu0 ht hw).2 ⟨orbitDirection_zero, h1, h2⟩, map_zero]
    rfl
  exact congrArg Prod.snd ((map_eq_zero_iff _ extendedSection.injective).1
    (congrArg DFunLike.coe h3))

/-- The monopoles where the functional is Morse are non-degenerate. -/
theorem IsMonopole.isNondegenerate_of_isMorseAt (hM : IsMorseAt he u q x) :
    IsNondegenerate he u q (blowUp e x) := by
  have hn := contMDiff_direction he u hu hu0
  have hinj : ∀ v, sliceOperator hn ht.smooth hx.smooth v = 0 → v = 0 := fun v hv => by
    have hw := isSmoothExtended_symm v.contMDiff
    obtain ⟨h1, h2, h3⟩ := (hx.pairHessian_eq_zero_iff hu hu0 ht hw).1
      ((map_eq_zero_iff _ extendedSection.injective).1 (congrArg DFunLike.coe hv))
    exact FrameFields.ext' ((map_eq_zero_iff _ extendedSection.symm.injective).1
      (Prod.ext (eq_zero_of_orbitDirection_eq_zero hu0 hx.spinor_ne_zero hw.1 h1)
        (hM.eq_zero _ hw.2 h2 h3)))
  refine (hx.isNondegenerate_blowUp_iff hu hu0 ht).2 ⟨(injective_iff_map_eq_zero _).2 hinj,
    fun w => ?_⟩
  obtain ⟨v, hv, -⟩ := (solvableOperator_sliceOperator ht.smooth hx.smooth ht hu hu0
    hn).exists_apply_sub_eq 0 (f := w) fun z hz => by
      rw [hinj z (by simpa using hz), inner_zero_right]
  exact ⟨v, by simpa using hv⟩

/-- At a non-degenerate monopole the inverse of the extended Hessian is bounded. -/
theorem IsMonopole.exists_norm_le_sliceOperator (hN : IsNondegenerate he u q (blowUp e x)) :
    ∃ C, ∀ v, ‖v‖ ≤ C *
      ‖sliceOperator (he := he) (contMDiff_direction he u hu hu0) ht.smooth hx.smooth v‖ :=
  (MonopoleKnot.exists_norm_le_sliceOperator hu hu0 ht hx.smooth).imp fun C hC v => hC v fun z hz =>
    by rw [(injective_iff_map_eq_zero _).1 ((hx.isNondegenerate_blowUp_iff hu hu0 ht).1 hN).1 z hz,
      inner_zero_left]

end Monopole

end FurtherProofs.MonopoleKnot
