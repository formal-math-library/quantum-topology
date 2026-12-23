/-
The operators between those of pairs and those of the blow-up have a gap at critical points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.SmoothEigenvector
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.GapPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ImaginaryEigenvalue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MixedTerm

/-!
# The gap between pairs and the blow-up

At a non-degenerate critical point off the boundary of the blow-up no operator on the path from the
extended Hessian of the monopole below it to the operator of the point has an imaginary eigenvalue.

## Main result

* `FurtherProofs.MonopoleKnot.hasGap_mixedTerm`.
-/

open Set Module Filter Topology UniformSpace MeasureTheory Manifold MonopoleFloer
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction spinorSMul)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace unitInterval

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {c : BlownUp Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  (hT : SolvableOperator (freeOperator (he := e.isFrame) hn))
  (hq : IsTame e.isFrame u q)

include hu hu0 hT

omit [ConnectedSpace Y] in
/-- The terms of order zero on the path have formal adjoints. -/
theorem mixedTerm_mem_adjointableTerms (hc : IsConfiguration e.toFun c) (hr : c.radius ≠ 0)
    (z : ℝ) : mixedTerm hn hq.isSmoothMap hc hr z ∈ adjointableTerms hT := by
  have h (r : ℝ) := stretch_mem_adjointableTerms hu hu0 hn hT (spinorField e hc.1.2) r
  have h1 := sliceOperator_add_mem_adjointableTerms hu hu0 hn hq hT (isSmoothField_blowDown hc.1)
  have h2 := freeOperator_sub_pairTerm (he := e.isFrame) hn hq.isSmoothMap
    (isSmoothField_blowDown hc.1)
  rw [← neg_inj, neg_neg, neg_sub] at h2
  rw [← h2, sub_add_cancel] at h1
  exact mul_mem (h _) (add_mem ((adjointableTerms hT).smul_mem h1 _) ((adjointableTerms hT).smul_mem
    (mul_mem (h _) (pointTerm_mem_adjointableTerms hu hu0 hn hq hT hc hr)) _))

/-- **There is a gap** at non-degenerate critical points. -/
theorem hasGap_mixedTerm (hr : c.radius ≠ 0) (hN : IsNondegenerate e.isFrame u q c) (z : I)
    {B : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair)}
    (hB : ∀ v : FrameFields e.isFrame SpinorPair, B v =
      (mixedTerm hn hq.isSmoothMap hN.1.1 hr z v : Completion _)) :
    HasGap (freeOperator (he := e.isFrame) hn) 0 B := by
  obtain ⟨Q', hQ, hQQ⟩ := mixedTerm_mem_adjointableTerms hu hu0 hT hq hN.1.1 hr z
  refine hasGap_of_inner_eq hB hQQ fun m τ x y hm h => ?_
  obtain rfl := abs_nonpos_iff.1 hm
  obtain ⟨v, w, rfl, rfl, hv, hw⟩ := h.exists_coe_eq (hasSmoothCore_freeOperator hu hu0 hn hT)
    (fun n => (hQ n).1) hQQ
  have hz : 0 < 1 - (z : ℝ) + z * c.radius :=
    (lt_min one_pos (hN.1.1.2.1.lt_of_ne' hr)).trans_le (min_one_le_add_mul z _)
  have hφ (y : Y) :
      ⟪spinorSMul (direction e.isFrame u y) Complex.I (c.spinor y), c.spinor y⟫ = 0 := by
    rw [real_inner_comm, inner_spinorSMul_I]
  have hψ := contMDiff_spinorSMul (he := e.isFrame) (u := u) hn (contMDiff_const (c := Complex.I))
    hN.1.1.1.2
  set R := stretch e (spinorField e hN.1.1.1.2) (1 - z + z * c.radius)
  have key (v w : FrameFields e.isFrame SpinorPair) (μ : ℝ)
      (h : mixedTerm hn hq.isSmoothMap hN.1.1 hr z v - freeOperator hn v = μ • w) :
      pairHessian e.isFrame u q c.blowDown (extendedSection.symm ⇑(R v)) + (fun y =>
        z / (1 - z + z * c.radius) * (∫ y, ⟪spinorSMul (direction e.isFrame u y) Complex.I
          (c.spinor y), (extendedSection.symm ⇑(R v)).2.2 y⟫ ∂frameVolume e.toFun) *
            ‖c.spinor y‖ ^ 2, 0) = μ • extendedSection.symm ⇑(R w) := by
    have h1 := LinearMap.congr_fun (stretch_mul_mixedTerm_sub hn hq.isSmoothMap hN.1.1 hr hz.ne') v
    have h2 : spinorField e (contMDiff_blownGradient hn hq.isSmoothMap hN.1.1 hr) = 0 :=
      FrameFields.ext' ((congrArg (fun v : Tangent Y => extendedSection (0, 0, v.2.2)) hN.1.2).trans
        (map_zero extendedSection))
    have h3 : (blownGradient e.isFrame u q c).2.1 = 0 :=
      congrArg (fun v : Tangent Y => v.2.1) hN.1.2
    have h4 : ∫ y, ⟪spinorSMul (direction e.isFrame u y) Complex.I (c.spinor y),
        (extendedSection.symm ⇑(R v)).2.2 y⟫ ∂frameVolume e.toFun =
          (1 - z + z * c.radius) * ⟪spinorField e hψ, v⟫ :=
      (inner_tripleField (e := e) ⟨contMDiff_const, contMDiff_const, hψ⟩ (R v)).symm.trans
        (inner_stretch hN.1.1.1.2 hψ hφ _ v)
    have h5 : stretchDeriv e (spinorField e hN.1.1.1.2) 0 c.radius 0 = 0 := by simp [stretchDeriv]
    rw [h2, h3, h5, sub_zero, Module.End.mul_apply, LinearMap.sub_apply, h, map_smul] at h1
    have h6 := congrArg (fun v : FrameFields e.isFrame SpinorPair => extendedSection.symm ⇑v) h1
    simp only [FrameFields.coe_smul, FrameFields.coe_add, map_smul, map_add, LinearMap.add_apply,
      LinearMap.smul_apply, symm_orbitTerm, Module.End.mul_apply, coe_sliceOperator,
      LinearEquiv.symm_apply_apply] at h6
    rw [h4, h6]
    congr 1
    refine Prod.ext (funext fun y => ?_) (by simp)
    simp [← mul_assoc, hz.ne']
  obtain ⟨h1, h2⟩ := eq_zero_of_pairHessian_add hu hu0 hq hN.1 hr hN (div_nonneg z.2.1 hz.le)
    (isSmoothExtended_symm (R v).contMDiff) (isSmoothExtended_symm (R w).contMDiff)
    (key v w (-τ) (by simpa using hv)) (key w v τ (by simpa using hw))
  rw [LinearEquiv.map_eq_zero_iff] at h1 h2
  rw [eq_zero_of_stretch_eq_zero hN.1.1 hz.ne' (DFunLike.coe_injective (h1.trans
    FrameFields.coe_zero.symm)), eq_zero_of_stretch_eq_zero hN.1.1 hz.ne' (DFunLike.coe_injective
      (h2.trans FrameFields.coe_zero.symm))]
  exact ⟨Completion.coe_zero, Completion.coe_zero⟩

end FurtherProofs.MonopoleKnot
