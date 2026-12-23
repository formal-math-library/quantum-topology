/-
The extended Hessians at a pair and at its gauge transform, and the flow between them.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Orbits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.GaugeDegree
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.Negative
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.ZeroPart
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Solvable

/-!
# The flow to a gauge transform

A gauge transformation carries the extended Hessian at a pair to the one at its transform.  It
multiplies the spinors by a field of unit quaternions, so the spectral flow between the two
operators is minus the degree of this field, and by this number the Chern-Simons-Dirac functional
changes, up to the factor `2 π²`.

## Main results

* `FurtherProofs.MonopoleKnot.pairHessian_gaugeField`: the extended Hessian at the transform.
* `FurtherProofs.MonopoleKnot.exists_isZeroPart_sliceOperator`: its part of order zero.
* `FurtherProofs.MonopoleKnot.boundedFlow_gaugeField`: flow and functional.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed
open SeibergWitten (direction spinorSMul spinorSMul_add spinorSMul_smul spinorSMul_spinorSMul
  direction_sq_add_sq_add_sq)

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Hessian

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x : MonopoleFloer.Field Y} {g : Y → ℂ}

/-- Gauge transformations act linearly on variations. -/
theorem turnField_add (h k : MonopoleFloer.Field Y) :
    turnField he u g (h + k) = turnField he u g h + turnField he u g k :=
  Prod.ext rfl (funext fun _ => spinorSMul_add _ _ _ _)

/-- The gauge orbit of a transform. -/
theorem orbitDirection_gaugeField (hu0 : ∀ y, u y ≠ 0) (f : Y → ℝ) :
    orbitDirection he u (gaugeField he u g x) f = turnField he u g (orbitDirection he u x f) := by
  refine Prod.ext rfl (funext fun y => ?_)
  have hn := direction_sq_add_sq_add_sq he u (hu0 y)
  simp only [orbitDirection, gaugeField, turnField, spinorSMul_smul, spinorSMul_spinorSMul hn,
    mul_comm Complex.I]

/-- The adjoint of the infinitesimal action at a transform. -/
theorem orbitAdjoint_gaugeField (hu0 : ∀ y, u y ≠ 0) (hg : g ∈ gaugeGroup Y)
    (h : MonopoleFloer.Field Y) : orbitAdjoint he u (gaugeField he u g x) (turnField he u g h) =
      orbitAdjoint he u x h := by
  funext y
  have hn := direction_sq_add_sq_add_sq he u (hu0 y)
  have h1 : spinorSMul (direction he u y) Complex.I (spinorSMul (direction he u y) (g y) (x.2 y)) =
      spinorSMul (direction he u y) (g y) (spinorSMul (direction he u y) Complex.I (x.2 y)) := by
    rw [spinorSMul_spinorSMul hn, spinorSMul_spinorSMul hn, mul_comm]
  simp only [orbitAdjoint, gaugeField, turnField, h1, inner_spinorSMul hn (hg.2 y)]

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

/-- The derivative of the gradient at a transform. -/
theorem fieldDerivative_gradient_gaugeField (hu0 : ∀ y, u y ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (ht : IsTame he u q)
    (hg : g ∈ gaugeGroup Y) (hx : IsSmoothField x) {h : MonopoleFloer.Field Y}
    (hh : IsSmoothField h) :
    fieldDerivative (gradient he u q) ![turnField he u g h] (gaugeField he u g x) =
      turnField he u g (fieldDerivative (gradient he u q) ![h] x) := by
  have hq := isSmoothMap_gradient hn ht.smooth
  have h1 := hq.hasDerivAt_line hx hh
  have h2 := hq.hasDerivAt_line (isSmoothField_gaugeField hn hg hx)
    (isSmoothField_turnField hn hg hh)
  have h3 : ∀ s : ℝ, gradient he u q (gaugeField he u g x + s • turnField he u g h) =
      turnField he u g (gradient he u q (x + s • h)) := fun s => by
    rw [← gaugeField_add_smul, gradient_gaugeField ht hu0 hn hg (isSmoothField_add_smul hx hh s)]
  simp only [h3] at h2
  refine Prod.ext (funext fun y => (h2 y).1.unique (h1 y).1) (funext fun y => (h2 y).2.unique ?_)
  simp only [turnField, spinorSMul_eq_mul_gaugeQuaternion]
  exact (h1 y).2.mul_const _

/-- **The extended Hessian at a gauge transform.** -/
theorem pairHessian_gaugeField (hu0 : ∀ y, u y ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (ht : IsTame he u q)
    (hg : g ∈ gaugeGroup Y) (hx : IsSmoothField x) {w : Extended Y} (hw : IsSmoothExtended w) :
    pairHessian he u q (gaugeField he u g x) (w.1, turnField he u g w.2) =
      ((pairHessian he u q x w).1, turnField he u g (pairHessian he u q x w).2) := by
  simp only [pairHessian, orbitAdjoint_gaugeField hu0 hg, orbitDirection_gaugeField hu0,
    fieldDerivative_gradient_gaugeField hu0 hn ht hg hx hw.2, turnField_add]

/-- The part of order zero of the extended Hessian of a tame perturbation. -/
theorem exists_isZeroPart_sliceOperator
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (ht : IsTame he u q)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hq : IsSmoothMap q)
    (hx : IsSmoothField x) :
    ∃ Z, IsZeroPart sliceSymbol Z (sliceOperator (he := he) hn hq hx) := by
  obtain ⟨C, hC⟩ := exists_jetNorm_perturbationOperator_le hq hx ht 0
  rw [sliceOperator_eq_add]
  exact exists_isZeroPart (contMDiff_sliceTerm hu hu0 hx).continuous (coe_sliceOperator_zero hn hx)
    fun v => by
      rw [FrameFields.norm_eq, FrameFields.norm_eq]
      exact hC v

end Hessian

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e : InstantonFloer.Closed.OrientedFrame o)

/-- Right multiplication of the spinors by a function with values in the unit quaternions. -/
theorem exists_isGaugeField_sliceSymbol {h : M → ℍ[ℝ]}
    (hh : h ∈ InstantonFloer.Closed.gaugeGroup M) :
    ∃ G G' : M → SpinorPair →L[ℝ] SpinorPair, ∃ hG : IsGaugeField (I := 𝓡 3) sliceSymbol G G',
      (∀ y v w, G y (WithLp.toLp 2 (v, w)) = WithLp.toLp 2 (v, w * h y)) ∧
        (gaugeFlow e.isFrame isFrameChange_one hG : ℝ) =
          InstantonFloer.Closed.gaugeDegree e h := by
  have h₁ := isGaugeField_rightMul hh
  have h₂ : IsGaugeField (I := 𝓡 3) (fun k => -sliceClifford k)
      (fun x => (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (h x))
      (fun x => (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (star (h x))) :=
    ⟨h₁.smooth, h₁.smooth', h₁.norm_map, h₁.apply_inv, fun x a v => by
      simp only [_root_.neg_apply, map_neg, h₁.comm]⟩
  have hc := isCliffordSystem_sliceClifford
  have hc' : IsCliffordSystem fun k => -sliceClifford k :=
    ⟨fun i p q => by simp [hc.skew i p q], fun i j p => by simpa using hc.clifford i j p⟩
  let W := LinearIsometryEquiv.withLpProdComm 2 ℝ ℍ[ℝ] ℍ[ℝ]
  have hW : ∀ a v w, sliceSymbol a (W (WithLp.toLp 2 (v, w))) =
      W (WithLp.toLp 2 ((-sliceClifford a) v, sliceClifford a w)) := fun a v w => rfl
  have hG := isGaugeField_onLeft hW h₂
  refine ⟨_, _, hG, fun y v w => onLeft_apply W _ w v, ?_⟩
  rw [gaugeFlow_eq_of_summand hW e.isFrame hc' hc isCliffordSystem_sliceSymbol isFrameChange_one h₂
    hG fun y v w => onLeft_apply W _ v w, gaugeFlow_neg hc e.isFrame isFrameChange_one
      (fun _ => rfl) h₁ h₂, Int.cast_neg, gaugeFlow_rightMul e hh, neg_neg]

variable {u : (x : M) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field M → MonopoleFloer.Field M}
  {x : MonopoleFloer.Field M} {g : M → ℂ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))) (hu0 : ∀ x, u x ≠ 0)
  (ht : IsTame e.isFrame u q) (hg : g ∈ gaugeGroup M) (hx : IsSmoothField x)

include hu hu0 ht hg hx

/-- **The flow to a gauge transform** is the change of the functional, up to the factor `2 π²`. -/
theorem boundedFlow_gaugeField (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))
    (hq : IsSmoothMap q) (hx' : IsSmoothField (gaugeField e.isFrame u g x))
    {Z Z' : Lp SpinorPair 2 (frameVolume e.toFun) →L[ℝ] Lp SpinorPair 2 (frameVolume e.toFun)}
    (hZ : IsZeroPart sliceSymbol Z (sliceOperator (he := e.isFrame) hn hq hx))
    (hZ' : IsZeroPart sliceSymbol Z' (sliceOperator (he := e.isFrame) hn hq hx')) :
    2 * Real.pi ^ 2 * boundedFlow (SeibergWitten.jetValue e.isFrame SpinorPair)
        (diracL e.isFrame sliceSymbol _ isFrameChange_one) Z Z' =
      chernSimonsDirac e.isFrame u (gaugeField e.isFrame u g x) -
        chernSimonsDirac e.isFrame u x := by
  obtain ⟨L, hL⟩ := exists_isGradientOf_gradient hu hu0 ht
  obtain ⟨G, G', hG, hGh, hflow⟩ :=
    exists_isGaugeField_sliceSymbol e (gaugeQuaternion_mem hu0 hn hg)
  rw [hZ.boundedFlow_eq_neg_gaugeFlow isCliffordSystem_sliceSymbol hZ'
    (isSymmetric_sliceOperator hn _ hx hL) (isSymmetric_sliceOperator hn _ hx' hL) hG
      fun v w hvw y => ?_, Int.cast_neg, hflow, chernSimonsDirac_gaugeField_sub e hu hu0 hg hx]
  · ring
  · have h1 : ∀ (a : Extended M) y, extendedSection (a.1, turnField e.isFrame u g a.2) y =
        G y (extendedSection a y) := fun a y => by
      rw [extendedSection_apply, extendedSection_apply, hGh]
      simp only [turnField, spinorSMul_eq_mul_gaugeQuaternion]
    have h2 : extendedSection.symm ⇑w = ((extendedSection.symm ⇑v).1,
        turnField e.isFrame u g (extendedSection.symm ⇑v).2) :=
      (LinearEquiv.symm_apply_eq _).2 (funext fun y => by
        rw [h1, LinearEquiv.apply_symm_apply, hvw])
    rw [coe_sliceOperator, coe_sliceOperator, h2, ← h1, pairHessian_gaugeField hu0 hn ht hg hx
      (isSmoothExtended_symm v.contMDiff)]

end FurtherProofs.MonopoleKnot
