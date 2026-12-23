/-
Solutions of the equation of anti-self-duality on closed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.CurvatureSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Solution
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.MeanFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.QuadraticOrders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SliceEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Divergence

/-!
# Solutions on closed four-manifolds

Let the connection zero be the centre of a slice over a closed four-manifold.  The anti-self-dual
connections in the slice solve one equation.  A family of them which is smooth as a family of forms
of class `L²_1` is smooth in the parameter and the point together.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.isCoclosed_and_isSolution_iff`: the equation.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isSmoothFamily_of_isJet`: smooth families.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Module Filter
open FurtherProofs.PropertyP (formBracket selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- **The anti-self-dual connections in the slice** through the connection zero. -/
theorem isCoclosed_and_isSolution_iff [BoundarylessManifold I M] [SigmaCompactSpace M]
    {a : M → PropertyP.FormSpace} (ha : F.IsConnection a) :
    F.IsCoclosed 0 a ∧ F.IsSolution 0 a ↔ ∀ x, F.deformation 0 a x +
      (1 / 2 : ℝ) • formBracket (a x) (a x) = -selfDualForm (F.selfDualCurvature 0) x := by
  have h1 (x : M) : formBracket (a x) (a x) 0 = 0 := (PropertyP.formBracket_apply_zero _ _).trans
    (Finset.sum_eq_zero fun i _ => (Ring.lie_def (a x i) (a x i)).trans (sub_self _))
  have h2 (i : Fin 3) (x : M) : F.selfDualCurvature a i x = F.selfDualCurvature 0 i x +
      F.deformation 0 a x i.succ + (1 / 2 : ℝ) • formBracket (a x) (a x) i.succ := by
    have h3 := selfDualCurvature_add (isConnection_zero.1.isDiffAt x) (ha.1.isDiffAt x) i
    simpa only [Pi.zero_apply, zero_add] using h3
  have h3 (x : M) : F.deformation 0 a x + (1 / 2 : ℝ) • formBracket (a x) (a x) =
      -selfDualForm (F.selfDualCurvature 0) x ↔
        F.deformation 0 a x 0 = 0 ∧ ∀ i, F.selfDualCurvature a i x + 0 = 0 := by
    rw [PiLp.ext_iff, Fin.forall_fin_succ]
    refine and_congr ?_ (forall_congr' fun i => ?_)
    · show F.deformation 0 a x 0 + (1 / 2 : ℝ) • formBracket (a x) (a x) 0 = -0 ↔ _
      rw [h1, smul_zero, add_zero, neg_zero]
    · show F.deformation 0 a x i.succ + (1 / 2 : ℝ) • formBracket (a x) (a x) i.succ =
        -F.selfDualCurvature 0 i x ↔ _
      rw [h2, add_zero, add_assoc, eq_neg_iff_add_eq_zero, add_comm]
  rw [isCoclosed_iff isConnection_zero ha, forall_congr' h3, forall_and]
  exact and_congr .rfl ⟨fun h x i => h.selfDualCurvature_add i x, fun h => ⟨ha, fun i x => h x i⟩⟩

/-- **Smooth families of anti-self-dual connections** in the slice through the connection zero. -/
theorem isSmoothFamily_of_isJet [I.Boundaryless] [CompactSpace M] (hE : finrank ℝ E = 4) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {U : Set P} (hU : IsOpen U) {J : P → F.imaginaryForms.jets}
    (hJ : ContDiffOn ℝ ∞ J U) {w : P → M → ImaginaryForm 4}
    (hw : ∀ p ∈ U, F.imaginaryForms.IsJet (J p).1 (w p))
    (hs : ∀ p ∈ U, F.IsCoclosed 0 (fun x => toForm (w p x)) ∧
      F.IsSolution 0 fun x => toForm (w p x)) : F.imaginaryForms.IsSmoothFamily U w := by
  refine F.imaginaryForms.isSmoothFamily_of_contDiffOn_Lp hU (fun p hp => (hw p hp).isSmooth)
    (fun p hp => ?_) (F.imaginaryForms.jetValue.contDiff.comp_contDiffOn hJ)
      fun p hp => (hw p hp).fst_ae_eq
  obtain ⟨ε, hε, h1⟩ := F.isParallelSymbol_valueSymbol.exists_orderSize_le_near hE
    isDiracSymbol_valueSymbol (F.isParallelPairing_formBracket.const_smul (-(1 / 2)))
    (F.isSmooth_selfDualCurvature isConnection_zero.1).neg
    (isConnection_toForm (hw p hp).isSmooth).1
  intro _ _ m
  obtain ⟨D, hD⟩ := h1 m
  have h2 := ENNReal.Tendsto.const_mul (a := C) (tendsto_iff_edist_tendsto_0.1
    (hJ.continuousOn.continuousAt (hU.mem_nhds hp))) (Or.inr ENNReal.coe_ne_top)
  rw [mul_zero] at h2
  refine ⟨D, ((hU.eventually_mem hp).and (h2.eventually_le_const
    (ENNReal.coe_pos.2 hε))).mono fun q ⟨hq, hq'⟩ x _ => ?_⟩
  have h3 := isConnection_toForm (hw q hq).isSmooth
  have h4 := hD _ h3.1 (fun x => ?_) ?_ x
  · refine le_trans ?_ h4
    have h5 := isParallel_imaginaryPart.orderSize_le norm_imaginaryPart_le m h3.1 x
    simpa only [ContinuousLinearMap.coe_coe, imaginaryPart_toForm] using h5
  · have h5 := (isCoclosed_and_isSolution_iff h3).1 (hs q hq) x
    rw [deformation_eq, Pi.zero_apply, map_zero, zero_apply, add_zero,
      ← eq_sub_iff_add_eq, sub_eq_add_neg, ← neg_smul] at h5
    exact h5
  · have h5 := ((hw q hq).sub (hw p hp)).fst_ae_eq
    refine (eLpNorm_congr_norm_ae (h5.mono fun x hx => ?_)).trans_le ((hC (J q - J p)).trans ?_)
    · rw [← map_sub, toForm.norm_map]
      exact congrArg norm hx.symm
    · rwa [← edist_eq_enorm_sub]

end FurtherProofs.InstantonKnot.QuaternionBundle
