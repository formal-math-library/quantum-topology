/-
Tangent vectors near approximate solutions of the linearised equation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.UniformInverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.KernelFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends

/-!
# Tangent vectors near approximate ones

A form which almost solves the linearised equation at a regular solution is near a solution of it,
in the mean.  The constant depends only on a bound for the adjoint of the linearised equation.  If
the form vanishes outside of a set, then there is a unit tangent vector which is small there.

## Main definitions

* `FurtherProofs.InstantonKnot.Perturbation.IsNearlyTangent P A v s η`: a tangent vector near `v`.
* `FurtherProofs.InstantonKnot.Perturbation.HasTangentNear P A U ε`: a unit tangent vector which
  is small outside of `U`.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.IsNearlyTangent.hasTangentNear`: unit tangent vectors.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isNearlyTangent`: tangent vectors near forms
  which almost solve the linearised equation.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F}

namespace Perturbation

/-- There is a tangent vector at the solution `A` with distance at most `η` from the form `v`, whose
norm is at least `s`. -/
structure IsNearlyTangent (P : Perturbation F) (A v : M → FormSpace) (s η : ℝ) : Prop where
  isConnection : F.IsConnection v
  le_eLpNorm : ENNReal.ofReal s ≤ eLpNorm v 2 T.volume
  exists_mem : ∃ w ∈ P.problem.tangentSpace ((), A),
    eLpNorm (fun x => v x - toForm (w.2.1 x)) 2 T.volume ≤ ENNReal.ofReal η

/-- Larger distances. -/
theorem IsNearlyTangent.mono {A v : M → FormSpace} {s η η' : ℝ} (h : P.IsNearlyTangent A v s η)
    (hη : η ≤ η') : P.IsNearlyTangent A v s η' :=
  ⟨h.1, h.2, h.3.imp fun _ hw => ⟨hw.1, hw.2.trans (ENNReal.ofReal_le_ofReal hη)⟩⟩

/-- There is a unit tangent vector at the solution `A` of norm at most `ε` outside of `U`. -/
def HasTangentNear (P : Perturbation F) (A : M → FormSpace) (U : Set M) (ε : ℝ≥0∞) : Prop :=
  ∃ w ∈ P.problem.tangentSpace ((), A), eLpNorm (fun x => toForm (w.2.1 x)) 2 T.volume = 1 ∧
    eLpNorm (fun x => toForm (w.2.1 x)) 2 (T.volume.restrict Uᶜ) ≤ ε

/-- **Unit tangent vectors.**  If a form is near a tangent vector, then a multiple of it is near a
unit tangent vector, which is small where the form vanishes. -/
theorem IsNearlyTangent.exists_unit {A v : M → FormSpace} {s η : ℝ}
    (h : P.IsNearlyTangent A v s η) (hs : 0 < s) (hη : η ≤ s / 2) :
    ∃ w ∈ P.problem.tangentSpace ((), A), eLpNorm (fun x => toForm (w.2.1 x)) 2 T.volume = 1 ∧
      (∀ U : Set M, (∀ x ∉ U, v x = 0) → eLpNorm (fun x => toForm (w.2.1 x)) 2
        (T.volume.restrict Uᶜ) ≤ ENNReal.ofReal (η / (s / 2))) ∧
      ∃ c : ℝ, ‖c‖ₑ ≤ (ENNReal.ofReal (s / 2))⁻¹ ∧
        eLpNorm (fun x => toForm (w.2.1 x) - c • v x) 2 T.volume ≤
          ENNReal.ofReal (η / (s / 2)) := by
  obtain ⟨hv, hsv, w, hw, hwv⟩ := h
  set f : M → FormSpace := fun x => toForm (w.2.1 x)
  replace hwv : eLpNorm (v - f) 2 T.volume ≤ ENNReal.ofReal η := hwv
  have hw2 := MetricBundle.isJet_smoothJet w.2
  have hf : AEStronglyMeasurable f T.volume :=
    (QuaternionBundle.isConnection_toForm hw2.isSmooth).1.stronglyMeasurable.aestronglyMeasurable
  have hfn : eLpNorm f 2 T.volume ≠ ⊤ := by
    refine ne_of_eq_of_ne (eLpNorm_congr_norm_ae ?_)
      (Lp.eLpNorm_ne_top (F.imaginaryForms.jetValue (F.imaginaryForms.smoothJet w.2)))
    filter_upwards [hw2.fst_ae_eq] with x hx
    exact (toForm.norm_map _).trans (congrArg norm hx.symm)
  have h2 : ENNReal.ofReal (s / 2) ≤ eLpNorm f 2 T.volume := by
    have h3 : eLpNorm v 2 T.volume ≤ ENNReal.ofReal (s / 2) + eLpNorm f 2 T.volume := by
      refine (congrArg (eLpNorm · 2 T.volume) (sub_add_cancel v f).symm).trans_le
        ((eLpNorm_add_le (hv.1.stronglyMeasurable.aestronglyMeasurable.sub hf) hf one_le_two).trans
          (add_le_add_left (hwv.trans (ENNReal.ofReal_le_ofReal hη)) _))
    refine ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top
      (le_trans (le_of_eq ?_) (hsv.trans h3))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  set n := eLpNorm f 2 T.volume
  have hn : n ≠ 0 := ((ENNReal.ofReal_pos.2 (by positivity)).trans_le h2).ne'
  have h4 : 0 < n.toReal := ENNReal.toReal_pos hn hfn
  have h5 : ‖n.toReal⁻¹‖ₑ = n⁻¹ := by
    rw [enorm_inv h4.ne', Real.enorm_eq_ofReal h4.le, ENNReal.ofReal_toReal hfn]
  have h6 : eLpNorm (fun x => toForm ((n.toReal⁻¹ • w).2.1 x) - n.toReal⁻¹ • v x) 2 T.volume ≤
      ENNReal.ofReal (η / (s / 2)) := by
    have h7 : (fun x => toForm ((n.toReal⁻¹ • w).2.1 x) - n.toReal⁻¹ • v x) =
        n.toReal⁻¹ • (f - v) := funext fun x => (smul_sub _ _ _).symm
    rw [h7, eLpNorm_const_smul, h5, eLpNorm_sub_comm, mul_comm,
      ENNReal.ofReal_div_of_pos (by positivity), div_eq_mul_inv]
    exact mul_le_mul' hwv (ENNReal.inv_le_inv.2 h2)
  refine ⟨n.toReal⁻¹ • w, Submodule.smul_mem _ _ hw, ?_, fun U hvU => ?_, n.toReal⁻¹,
    h5.trans_le (ENNReal.inv_le_inv.2 h2), h6⟩
  · have h7 : (fun x => toForm ((n.toReal⁻¹ • w).2.1 x)) = n.toReal⁻¹ • f := rfl
    rw [h7, eLpNorm_const_smul, h5, ENNReal.inv_mul_cancel hn hfn]
  · refine (eLpNorm_mono_measure _ (Measure.restrict_mono (compl_subset_compl.2 fun x hx => ?_)
      le_rfl)).trans ((eLpNorm_congr_norm_ae (ae_restrict_of_forall_mem
        hv.1.stronglyMeasurable.measurableSet_support.compl fun x hx => ?_)).trans_le
          ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans h6))
    · by_contra h
      exact hx (hvU x h)
    · rw [Function.notMem_support.1 hx, smul_zero, sub_zero]

/-- **Unit tangent vectors** which are small outside of a set.  The form near a tangent vector
vanishes there. -/
theorem IsNearlyTangent.hasTangentNear {A v : M → FormSpace} {s η : ℝ}
    (h : P.IsNearlyTangent A v s η) (hs : 0 < s) (hη : η ≤ s / 2) {U : Set M}
    (hvU : ∀ x ∉ U, v x = 0) : P.HasTangentNear A U (ENNReal.ofReal (η / (s / 2))) :=
  let ⟨w, hw, hw1, hU, _⟩ := h.exists_unit hs hη
  ⟨w, hw, hw1, hU U hvU⟩

end Perturbation

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- Tangent vectors near approximate ones, if the linearised equation has a right inverse. -/
private theorem Perturbation.isNearlyTangent {A : M → FormSpace} (hA : F.IsConnection A)
    (hb : ∃ k, ∀ x, ‖A x‖ ≤ k) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
    (hL : ∃ L, P.problem.IsLinearization ((), A) L)
    {Q : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] F.imaginaryForms.jets} {c : ℝ≥0}
    (hQ : ∀ w, P.sliceDeriv hA hb hC 0 (Q w) = w)
    (hQc : ∀ w, ‖F.imaginaryForms.jetValue (Q w)‖ ≤ c * ‖w‖) {v : M → FormSpace}
    (hv : F.IsConnection v) (hvc : HasCompactSupport v) {s b : ℝ}
    (hs : ENNReal.ofReal s ≤ eLpNorm v 2 T.volume)
    (hD : eLpNorm (fun x => F.deformation A v x + P.deriv A v x) 2 T.volume ≤ ENNReal.ofReal b) :
    P.IsNearlyTangent A v s (c * b) := by
  refine ⟨hv, hs, ?_⟩
  obtain ⟨L, hL⟩ := hL
  obtain ⟨J, hJ⟩ := hv.isSmooth_imaginaryPart.exists_isJet (hvc.comp_left (map_zero imaginaryPart))
  have hv' : (fun y => toForm (imaginaryPart (v y))) = v :=
    funext fun y => toForm_imaginaryPart fun i => hv.2 y i
  set D := P.sliceDeriv hA hb hC 0
  obtain ⟨w, hw⟩ := Perturbation.exists_smoothJet_eq hA hb hC
    (v := J - Q (D J)) (P := P) (by rw [map_sub, hQ, sub_self])
  refine ⟨((), w), (Perturbation.mem_tangentSpace_iff hL hA hb hC).2 ?_, ?_⟩
  · rw [hw, map_sub, hQ, sub_self]
  have h2 : eLpNorm (fun x => v x - toForm (w.1 x)) 2 T.volume =
      ‖F.imaginaryForms.jetValue (Q (D J))‖ₑ := by
    have h3 : F.imaginaryForms.jetValue (Q (D J)) =
        F.imaginaryForms.jetValue J - F.imaginaryForms.jetValue (F.imaginaryForms.smoothJet w) := by
      rw [hw, ← map_sub, sub_sub_cancel]
    rw [h3, Lp.enorm_def]
    refine eLpNorm_congr_norm_ae ?_
    filter_upwards [Lp.coeFn_sub (F.imaginaryForms.jetValue J)
      (F.imaginaryForms.jetValue (F.imaginaryForms.smoothJet w)), hJ.fst_ae_eq,
      (MetricBundle.isJet_smoothJet w).fst_ae_eq] with x h4 h5 h6
    have h5 : F.imaginaryForms.jetValue J x = imaginaryPart (v x) := h5
    have h6 : F.imaginaryForms.jetValue (F.imaginaryForms.smoothJet w) x = w.1 x := h6
    rw [h4, Pi.sub_apply, h5, h6, ← toForm.norm_map, map_sub, congrFun hv' x]
  have h7 : eLpNorm (fun x => F.deformation A v x + P.deriv A v x) 2 T.volume = ‖D J‖ₑ := by
    rw [Lp.enorm_def]
    refine eLpNorm_congr_norm_ae ?_
    filter_upwards [P.toForm_sliceDeriv hA hb hC hJ] with x hx
    rw [hv'] at hx
    rw [← hx, toForm.norm_map]
  rw [h7] at hD
  rw [h2, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  refine le_trans ?_ (mul_le_mul_right hD _)
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul c.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (hQc _)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε}

/-- **Tangent vectors near approximate ones** at bounded connections with a dual bound. -/
theorem QuaternionBundle.Ends.isNearlyTangent (W : F.Ends N ε) {A : M → FormSpace}
    (hA : F.theory.IsField A) {c : ℝ≥0} (hc : P.HasDualBound A univ c)
    (hL : ∃ L, P.problem.IsLinearization ((), A) L) {v : M → FormSpace} (hv : F.IsConnection v)
    (hvc : HasCompactSupport v) {s b : ℝ} (hs : ENNReal.ofReal s ≤ eLpNorm v 2 T.volume)
    (hD : eLpNorm (fun x => F.deformation A v x + P.deriv A v x) 2 T.volume ≤ ENNReal.ofReal b) :
    P.IsNearlyTangent A v s (c * b) := by
  have h := W.isEndSystem
  obtain ⟨S, hS⟩ := h.exists_isSobolevPiece_univ
  obtain ⟨B, hB⟩ := h.exists_isCurvatureBound fun k => (W.toEnd k).isSliceBundle_imaginaryForms
  obtain ⟨k, hk⟩ := hA.2
  replace hk (x : M) := (hk x).trans (Real.le_coe_toNNReal k)
  obtain ⟨Q, hQ, -, hQc⟩ := Perturbation.exists_rightInverse h.isExhaustion hB
    (F.imaginaryForms.isEmbedded hS) hA.1 hk hc
  exact Perturbation.isNearlyTangent hA.1 ⟨_, hk⟩ (F.imaginaryForms.isEmbedded hS) hL hQ hQc hv hvc
    hs hD

end FurtherProofs.InstantonKnot
