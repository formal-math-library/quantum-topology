/-
The derivatives of perturbations which see the forms on a compact set only.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.ValueDeriv
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Change

/-!
# Perturbations with compact domain

The values of a form of class `L²_1` on a compact set are a compact operator to `L²`.  So a
perturbation which sees these values only changes the linearised equation by a compact operator.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.HasCompactDomain.isCompactOperator_jetDeriv`: the
  derivative of the perturbation is compact.
* `FurtherProofs.InstantonKnot.Perturbation.sliceDeriv_eq_add`: the linearised equation for a sum
  of perturbations.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace} {P Q : Perturbation F}
  {C : ℝ≥0}

/-- **The linearised equation for a sum of perturbations.** -/
theorem sliceDeriv_eq_add {R : Perturbation F} (h : ∀ a, R.deriv A a = P.deriv A a + Q.deriv A a)
    (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C) :
    R.sliceDeriv hA hb hC 0 = P.sliceDeriv hA hb hC 0 + Q.jetDeriv hA hC 0 := by
  have h0 : R.jetDeriv hA hC 0 = P.jetDeriv hA hC 0 + Q.jetDeriv hA hC 0 := by
    refine ContinuousLinearMap.ext fun K => ?_
    refine MetricBundle.jets_induction (P := fun K => R.jetDeriv hA hC 0 K =
      P.jetDeriv hA hC 0 K + Q.jetDeriv hA hC 0 K) (isClosed_eq (by fun_prop) (by fun_prop))
        (fun K v _ hK => Lp.ext ?_) K
    rw [← valueDeriv_jetValue, ← valueDeriv_jetValue, ← valueDeriv_jetValue]
    filter_upwards [toForm_valueDeriv (P := R) hA hC hK, toForm_valueDeriv (P := P) hA hC hK,
      toForm_valueDeriv (P := Q) hA hC hK, Lp.coeFn_add
        (P.valueDeriv hA hC (F.imaginaryForms.jetValue K))
        (Q.valueDeriv hA hC (F.imaginaryForms.jetValue K))] with x h1 h2 h3 h4
    refine toForm.injective ?_
    rw [h4, Pi.add_apply, map_add, h1, h2, h3, h, Pi.add_apply]
  rw [sliceDeriv, h0, ← add_assoc]
  rfl

/-- **Perturbations with compact domain** are compact terms of the linearised equation. -/
theorem HasCompactDomain.isCompactOperator_jetDeriv (h : P.HasCompactDomain)
    (hA : F.IsConnection A) (hC : F.imaginaryForms.IsEmbedded C) :
    IsCompactOperator (P.jetDeriv hA hC 0) := by
  obtain ⟨L, hL, h⟩ := h
  obtain ⟨θ, hθ, hc, h1⟩ := T.exists_isBoundedCutoff hL
  refine (congrArg IsCompactOperator (funext fun K => ?_)).mp
    ((F.imaginaryForms.isCompactOperator_jetValue_jetSmul hθ hc).clm_comp (P.valueDeriv hA hC))
  show P.valueDeriv hA hC (F.imaginaryForms.jetValue (F.imaginaryForms.jetSmul hθ K)) = _
  rw [← valueDeriv_jetValue hA hC K]
  refine MetricBundle.jets_induction (P := fun K => P.valueDeriv hA hC (F.imaginaryForms.jetValue
    (F.imaginaryForms.jetSmul hθ K)) = P.valueDeriv hA hC (F.imaginaryForms.jetValue K))
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun K v _ hK => Lp.ext ?_) K
  have hK' : F.imaginaryForms.IsJet (F.imaginaryForms.jetSmul hθ K).1 fun x => θ x • v x :=
    hK.smulJet hθ
  have h2 := QuaternionBundle.isConnection_toForm hK.isSmooth
  have h3 := QuaternionBundle.isConnection_toForm hK'.isSmooth
  filter_upwards [toForm_valueDeriv hA hC hK, toForm_valueDeriv hA hC hK'] with x h4 h5
  refine toForm.injective (h5.trans (Eq.trans ?_ h4.symm))
  set b : M → FormSpace := fun y => toForm (θ y • v y) - toForm (v y)
  have hb : F.IsConnection b := h3.sub h2
  have h6 : P.majorant.toFun (fun y => ‖b y‖ₑ) = 0 := by
    have h7 := P.majorant.smul 0 (f := fun _ : M => (0 : ℝ≥0∞)) measurable_const
    simp only [ENNReal.coe_zero, zero_mul] at h7
    refine (h _ _ fun y hy => ?_).trans h7
    simp [b, (h1 y hy).self_of_nhds]
  have h8 := P.deriv_add hA h2 hb
  have h9 := P.enorm_deriv_le x hA hb
  rw [h6, Pi.zero_apply, nonpos_iff_eq_zero, enorm_eq_zero] at h9
  have h10 : (fun y => toForm (v y)) + b = fun y => toForm (θ y • v y) :=
    funext fun y => add_sub_cancel _ _
  rw [h10] at h8
  rw [h8, Pi.add_apply, h9, add_zero]

end FurtherProofs.InstantonKnot.Perturbation
