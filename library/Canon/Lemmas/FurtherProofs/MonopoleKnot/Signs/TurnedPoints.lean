/-
Gauge transformations of the operators that orient the critical points of the blow-up.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MixedTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Gauge

/-!
# The operators that orient a gauge transform

Gauge transformations act on the sections over a three-manifold: they multiply the spinors.  They
carry the operators of a critical point off the boundary of the blow-up to those of its transform,
and so for all operators on the path from the extended Hessian of the pair below the point.

## Main definition

* `FurtherProofs.MonopoleKnot.turnFields hn hu0 hg`: the action on sections.

## Main result

* `FurtherProofs.MonopoleKnot.carriesTerm_mixedTerm`: **the operators on the path**.
-/

open Set Module Filter Topology UniformSpace MeasureTheory Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction spinorSMul direction_sq_add_sq_add_sq)
open FarTopology.InstantonClosed.Cylinder (completionCongr_coe)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace unitInterval

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Action

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {g : Y → ℂ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ x, u x ≠ 0)
  (hg : g ∈ gaugeGroup Y)

/-- The section whose spinors are multiplied. -/
private def turnMap (v : FrameFields he SpinorPair) : FrameFields he SpinorPair :=
  .mk he (fun y => WithLp.toLp 2 ((v y).fst, spinorSMul (direction he u y) (g y) (v y).snd))
    (((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm :
      ℍ[ℝ] × ℍ[ℝ] →L[ℝ] SpinorPair).contMDiff.comp
        (((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp v.contMDiff).prodMk_space
          (contMDiff_spinorSMul hn hg.1 ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp v.contMDiff))))

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
include hu0 in
private theorem turnMap_inv {h : Y → ℂ} (hh : h ∈ gaugeGroup Y) (hgh : ∀ y, g y * h y = 1)
    (v : FrameFields he SpinorPair) : turnMap hn hg (turnMap hn hh v) = v :=
  FrameFields.ext' (funext fun y => WithLp.ofLp_injective 2 (Prod.ext rfl (by
    show spinorSMul _ (g y) (spinorSMul _ (h y) (v y).snd) = (v y).snd
    rw [SeibergWitten.spinorSMul_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)), mul_comm,
      hgh]
    simp [spinorSMul])))

/-- **Gauge transformations act on sections**: they multiply the spinors. -/
def turnFields : FrameFields he SpinorPair ≃ₗᵢ[ℝ] FrameFields he SpinorPair where
  toFun := turnMap hn hg
  invFun := turnMap hn (inv_mem_gaugeGroup hg)
  map_add' v w := FrameFields.ext' (funext fun y => WithLp.ofLp_injective 2
    (Prod.ext rfl (SeibergWitten.spinorSMul_add _ _ _ _)))
  map_smul' c v := FrameFields.ext' (funext fun y => WithLp.ofLp_injective 2
    (Prod.ext rfl (SeibergWitten.spinorSMul_smul _ _ _ _)))
  left_inv := turnMap_inv hn hu0 (inv_mem_gaugeGroup hg) hg fun y =>
    inv_mul_cancel₀ (norm_ne_zero_iff.1 (by simp [hg.2 y]))
  right_inv := turnMap_inv hn hu0 hg (inv_mem_gaugeGroup hg) fun y =>
    mul_inv_cancel₀ (norm_ne_zero_iff.1 (by simp [hg.2 y]))
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    exact congrArg (⟪(v y).fst, (v y).fst⟫ + ·)
      (inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) (hg.2 y) _ _)

/-- The values of the transform. -/
theorem turnFields_apply (v : FrameFields he SpinorPair) (y : Y) : turnFields hn hu0 hg v y =
    WithLp.toLp 2 ((v y).fst, spinorSMul (direction he u y) (g y) (v y).snd) :=
  rfl

/-- The triple of the transform. -/
theorem coe_turnFields (v : FrameFields he SpinorPair) :
    ⇑(turnFields hn hu0 hg v) = extendedSection ((extendedSection.symm ⇑v).1,
      turnField he u g (extendedSection.symm ⇑v).2) := by
  obtain ⟨w, h⟩ := extendedSection.surjective ⇑v
  rw [← h, LinearEquiv.symm_apply_apply]
  funext y
  rw [turnFields_apply, ← h, extendedSection_apply, extendedSection_apply]
  rfl

end Action

section Oriented

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {c : BlownUp Y} {g : Y → ℂ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) (hu0 : ∀ x, u x ≠ 0)
  (hg : g ∈ gaugeGroup Y)

/-- Stretchings are carried along. -/
theorem turnFields_stretch (f v : FrameFields e.isFrame SpinorPair) (t : ℝ) :
    turnFields hn hu0 hg (stretch e f t v) =
      stretch e (turnFields hn hu0 hg f) t (turnFields hn hu0 hg v) := by
  have h1 : turnFields hn hu0 hg (fieldMul e (contMDiff_const (c := sectionSpinor)) v) =
      fieldMul e (contMDiff_const (c := sectionSpinor)) (turnFields hn hu0 hg v) := rfl
  simp only [stretch, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    innerₛₗ_apply_apply, map_add, map_smul, h1, LinearIsometryEquiv.inner_map_map,
    Module.End.one_apply]

/-- The extended Hessian of a pair is carried along. -/
theorem turnFields_sliceOperator [T2Space Y] (hq : IsTame e.isFrame u q)
    {x x' : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hx' : IsSmoothField x')
    (h : x' = gaugeField e.isFrame u g x) (v : FrameFields e.isFrame SpinorPair) :
    sliceOperator hn hq.isSmoothMap hx' (turnFields hn hu0 hg v) =
      turnFields hn hu0 hg (sliceOperator hn hq.isSmoothMap hx v) := by
  subst h
  refine FrameFields.ext' ?_
  rw [coe_turnFields, coe_sliceOperator, coe_sliceOperator, coe_turnFields,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    pairHessian_gaugeField hu0 hn hq hg hx (isSmoothExtended_symm v.contMDiff)]

include hu0 in
omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- The spinor of a gauge transform, multiplied by a constant. -/
private theorem spinorSMul_gauge (z : ℂ) (y : Y) :
    spinorSMul (direction e.isFrame u y) z ((c.gauge (e := e.toFun) e.isFrame u g).spinor y) =
      spinorSMul (direction e.isFrame u y) (g y)
        (spinorSMul (direction e.isFrame u y) z (c.spinor y)) := by
  have h := direction_sq_add_sq_add_sq e.isFrame u (hu0 y)
  show spinorSMul _ z (spinorSMul _ (g y) (c.spinor y)) = _
  rw [SeibergWitten.spinorSMul_spinorSMul h, SeibergWitten.spinorSMul_spinorSMul h, mul_comm]

/-- The term of rank one is carried along. -/
theorem turnFields_orbitTerm (hc : IsConfiguration e.toFun c)
    (hc' : IsConfiguration e.toFun (c.gauge (e := e.toFun) e.isFrame u g))
    (v : FrameFields e.isFrame SpinorPair) :
    orbitTerm hn hc' (turnFields hn hu0 hg v) = turnFields hn hu0 hg (orbitTerm hn hc v) := by
  have h1 : spinorField e (contMDiff_spinorSMul (he := e.isFrame) (u := u) hn
      (contMDiff_const (c := Complex.I)) hc'.1.2) = turnFields hn hu0 hg (spinorField e
        (contMDiff_spinorSMul (he := e.isFrame) (u := u) hn (contMDiff_const (c := Complex.I))
          hc.1.2)) :=
    FrameFields.ext' (funext fun y => WithLp.ofLp_injective 2
      (Prod.ext rfl (spinorSMul_gauge hu0 Complex.I y)))
  rw [orbitTerm, orbitTerm, LinearMap.smulRight_apply, LinearMap.smulRight_apply, map_smul, h1,
    innerₛₗ_apply_apply, innerₛₗ_apply_apply, LinearIsometryEquiv.inner_map_map]
  congr 1
  refine FrameFields.ext' ?_
  have h2 : IsSmoothExtended ((fun y => ‖c.spinor y‖ ^ 2, 0) : Extended Y) :=
    ⟨(contDiff_norm_sq ℝ).contMDiff.comp hc.1.2, contMDiff_const, contMDiff_const⟩
  have h3 : extendedSection.symm ⇑(tripleField e h2) = (fun y => ‖c.spinor y‖ ^ 2, 0) :=
    extendedSection.symm_apply_apply _
  rw [coe_turnFields, h3]
  refine congrArg extendedSection
    (Prod.ext (funext fun y => ?_) (Prod.ext rfl (funext fun y => ?_)))
  · exact congrArg (· ^ 2) (SeibergWitten.norm_spinorSMul
      (direction_sq_add_sq_add_sq e.isFrame u (hu0 y)) (hg.2 y) _)
  · simp [turnField, spinorSMul]

/-- The operators on the path at smooth sections. -/
private theorem mixedTerm_turnFields [T2Space Y] (hq : IsTame e.isFrame u q)
    (hc : IsCriticalPoint e.isFrame u q c)
    (hc' : IsCriticalPoint e.isFrame u q (c.gauge (e := e.toFun) e.isFrame u g))
    (hr : c.radius ≠ 0) {z : ℝ} (hz : 1 - z + z * c.radius ≠ 0)
    (v : FrameFields e.isFrame SpinorPair) :
    mixedTerm hn hq.isSmoothMap hc'.1 hr z (turnFields hn hu0 hg v) -
        freeOperator hn (turnFields hn hu0 hg v) =
      turnFields hn hu0 hg (mixedTerm hn hq.isSmoothMap hc.1 hr z v - freeOperator hn v) := by
  have h0 {c : BlownUp Y} (hc : IsCriticalPoint e.isFrame u q c) (hr : c.radius ≠ 0)
      (hz : 1 - z + z * c.radius ≠ 0) (v : FrameFields e.isFrame SpinorPair) :
      stretch e (spinorField e hc.1.1.2) (1 - z + z * c.radius)
        (mixedTerm hn hq.isSmoothMap hc.1 hr z v - freeOperator hn v) =
      sliceOperator hn hq.isSmoothMap (isSmoothField_blowDown hc.1.1)
        (stretch e (spinorField e hc.1.1.2) (1 - z + z * c.radius) v) +
          z • orbitTerm hn hc.1 v := by
    have h1 : spinorField e (contMDiff_blownGradient hn hq.isSmoothMap hc.1 hr) = 0 :=
      FrameFields.ext' ((congrArg (fun v : Tangent Y => extendedSection (0, 0, v.2.2)) hc.2).trans
        (map_zero extendedSection))
    have h2 := LinearMap.congr_fun (stretch_mul_mixedTerm_sub hn hq.isSmoothMap hc.1 hr hz) v
    have h3 : (blownGradient e.isFrame u q c).2.1 = 0 := congrArg (fun v : Tangent Y => v.2.1) hc.2
    rw [h1, h3] at h2
    refine h2.trans ?_
    simp [stretchDeriv]
  have h1 : spinorField e hc'.1.1.2 = turnFields hn hu0 hg (spinorField e hc.1.1.2) := by
    refine FrameFields.ext' (funext fun y => WithLp.ofLp_injective 2 (Prod.ext rfl rfl))
  refine sub_eq_zero.1 (eq_zero_of_stretch_eq_zero hc'.1 hz
    ((map_sub _ _ _).trans (sub_eq_zero.2 ((h0 hc' hr hz _).trans ?_))))
  show sliceOperator hn hq.isSmoothMap (isSmoothField_blowDown hc'.1.1)
    (stretch e (spinorField e hc'.1.1.2) (1 - z + z * c.radius) (turnFields hn hu0 hg v)) +
      z • orbitTerm hn hc'.1 (turnFields hn hu0 hg v) = _
  rw [h1, ← turnFields_stretch, ← turnFields_stretch, h0 hc hr hz,
    turnFields_sliceOperator hn hu0 hg hq (isSmoothField_blowDown hc.1.1) _ (blowDown_gauge g c),
    turnFields_orbitTerm hn hu0 hg hc.1, map_add, map_smul]

/-- **The operators on the path are carried along** by gauge transformations. -/
theorem carriesTerm_mixedTerm [T2Space Y] (hq : IsTame e.isFrame u q)
    (hc : IsCriticalPoint e.isFrame u q c)
    (hc' : IsCriticalPoint e.isFrame u q (c.gauge (e := e.toFun) e.isFrame u g))
    (hr : c.radius ≠ 0) (z : I) {b b' : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair)}
    (hb : ∀ v : FrameFields e.isFrame SpinorPair, b v =
      (mixedTerm hn hq.isSmoothMap hc.1 hr z v : Completion _))
    (hb' : ∀ v : FrameFields e.isFrame SpinorPair, b' v =
      (mixedTerm hn hq.isSmoothMap hc'.1 hr z v : Completion _)) :
    CarriesTerm (-freeOperator hn) (turnFields hn hu0 hg) b b' := fun v => by
  have hz : 1 - (z : ℝ) + z * c.radius ≠ 0 :=
    ((lt_min one_pos (hc.1.2.1.lt_of_ne' hr)).trans_le (min_one_le_add_mul z _)).ne'
  have h := mixedTerm_turnFields hn hu0 hg hq hc hc' hr hz v
  rw [hb, hb', ← Completion.coe_add, ← Completion.coe_add, completionCongr_coe, LinearMap.neg_apply,
    LinearMap.neg_apply, ← sub_eq_add_neg, ← sub_eq_add_neg, h]

end Oriented

end FurtherProofs.MonopoleKnot
