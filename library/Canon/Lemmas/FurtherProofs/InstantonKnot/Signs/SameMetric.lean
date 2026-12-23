/-
The linearised equations of two families for the same metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.GluedFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FieldFamily

/-!
# The linearised equations for one metric

For parameters with the same metric the linearised equations of two families differ by the
derivatives of the perturbations only.  If the families have the same fixed perturbation, this is a
compact operator.

## Main results

* `FurtherProofs.InstantonKnot.Family.AgreesAt.operator_eq`: the same metric and perturbation.
* `FurtherProofs.InstantonKnot.Family.continuous_operator_of_metric_eq`: other metrics.
* `FurtherProofs.InstantonKnot.Family.operator_sub_mem_of_metric_eq`: the same metric.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace approximable)

noncomputable section

namespace FurtherProofs.InstantonKnot.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Λ' : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [FiniteDimensional ℝ Λ'] {P : Family F Λ} {P' : Family F Λ'} {l : Λ} {l' : Λ'}
  {A : M → FormSpace} {C : ℝ≥0} (hA : F.theory.IsField A) (hC : F.imaginaryForms.IsEmbedded C)
include hA hC

/-- For the same metric the linearised equations differ by the derivatives of the terms. -/
private theorem operator_sub_operator (hG : P.metric l = P'.metric l') {Q Q' : Perturbation F}
    (hQ : Q.toFun = P.term l) (hQ' : Q'.toFun = P'.term l') :
    P'.operator l' A - P.operator l A =
      Q'.sliceDeriv hA.1 hA.2 hC 0 - Q.sliceDeriv hA.1 hA.2 hC 0 := by
  obtain ⟨L, hL, h⟩ := P.exists_operator_eq l hA hC
  obtain ⟨L', hL', h'⟩ := P'.exists_operator_eq l' hA hC
  refine ContinuousLinearMap.ext fun J => MetricBundle.jets_induction (P := fun J =>
    (P'.operator l' A - P.operator l A) J =
      (Q'.sliceDeriv hA.1 hA.2 hC 0 - Q.sliceDeriv hA.1 hA.2 hC 0) J)
        (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _))
          (fun J w _ hJ => ?_) J
  have h1 : (Q'.sliceDeriv hA.1 hA.2 hC 0 - Q.sliceDeriv hA.1 hA.2 hC 0) J =
      Q'.valueDeriv hA.1 hC (F.imaginaryForms.jetValue J) -
        Q.valueDeriv hA.1 hC (F.imaginaryForms.jetValue J) := by
    rw [Perturbation.valueDeriv_jetValue, Perturbation.valueDeriv_jetValue]
    simp [Perturbation.sliceDeriv]
  have h2 (Q : Perturbation F) : Represents (Q.valueDeriv hA.1 hC (F.imaginaryForms.jetValue J))
      (Q.deriv A fun y => toForm (w y)) := Perturbation.toForm_valueDeriv hA.1 hC hJ
  have h3 : Represents (L (0, J)).1 _ := toForm_linearization hQ hA.1 hL hJ
  have h4 : Represents (L' (0, J)).1 _ := toForm_linearization hQ' hA.1 hL' hJ
  rw [hG] at h3
  rw [h1, _root_.sub_apply, h, h']
  exact (h4.sub h3).eq (((h2 Q').sub (h2 Q)).mono fun x hx =>
    hx.trans (add_sub_add_left_eq_sub _ _ _).symm)

/-- **The linearised equation** depends on the metric and on the perturbation alone. -/
theorem AgreesAt.operator_eq (h : P.AgreesAt l P' l') : P.operator l A = P'.operator l' A := by
  obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation l
  have h1 := operator_sub_operator hA hC h.1 hQ (hQ.trans h.2)
  exact (sub_eq_zero.1 (h1.trans (sub_self _))).symm

/-- **The metrics of a family and one perturbation**: the linearised equations are continuous. -/
theorem continuous_operator_of_metric_eq {P' : Λ → Family F Λ'} {m : Λ → Λ'}
    (hG : ∀ l, P.metric l = (P' l).metric (m l)) (hP : ∀ l l', P.term l = P.term l')
    (hP' : ∀ l l', (P' l).term (m l) = (P' l').term (m l')) :
    Continuous fun l => (P' l).operator (m l) A := by
  obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation 0
  obtain ⟨Q', -, hQ', -⟩ := (P' 0).exists_perturbation (m 0)
  exact ((P.continuous_operator hA hC).add continuous_const).congr fun l => (sub_eq_iff_eq_add'.1
    (operator_sub_operator hA hC (hG l) (hQ.trans (hP 0 l)) (hQ'.trans (hP' 0 l)))).symm

/-- **The same metric and the same fixed term**: the linearised equations differ by a limit of
operators of finite rank. -/
theorem operator_sub_mem_of_metric_eq (hG : P.metric l = P'.metric l')
    (h : P.fixedTerm = P'.fixedTerm) : P'.operator l' A - P.operator l A ∈ approximable _ _ := by
  obtain ⟨Q, R, hQ, hR, hd⟩ := P.exists_perturbation l
  obtain ⟨Q', R', hQ', hR', hd'⟩ := P'.exists_perturbation l'
  have h1 := Perturbation.sliceDeriv_eq_add (hd A) hA.1 hA.2 hC
  have h2 := Perturbation.sliceDeriv_eq_add (hd' A) hA.1 hA.2 hC
  rw [h] at h1
  have h3 := (operator_sub_operator hA hC hG hQ hQ').trans
    ((congrArg₂ (· - ·) h2 h1).trans (add_sub_add_left_eq_sub _ _ _))
  have h4 := (hR'.isCompactOperator_jetDeriv hA.1 hC).sub (hR.isCompactOperator_jetDeriv hA.1 hC)
  refine PropertyP.mem_approximable_of_isCompactOperator (K := P'.operator l' A - P.operator l A)
    ((congrArg IsCompactOperator (funext fun J => ?_)).mp h4)
  exact (DFunLike.congr_fun h3 J).symm

end FurtherProofs.InstantonKnot.Family
