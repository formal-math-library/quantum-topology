/-
The Hessian of a slice term at a peak.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.FlatFunction
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.GradientBound
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TermOperator

/-!
# The Hessian at a peak

At a connection where the function of a slice term is largest, the gradient vanishes and the Hessian
is not positive.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.IsPeak.toFun_eq_zero`: the gradient.
* `FurtherProofs.PropertyP.SliceTerm.IsPeak.inner_operator_nonpos`: the Hessian.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP.SliceTerm.IsPeak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E ∞ f univ}
  {S : SliceTerm hf q} {B : Fin 3 → N → ℍ[ℝ]} {δ : ℝ} (h : S.IsPeak B δ) (hB : IsConnection J q B)

include h hB

/-- The gradient vanishes at a peak. -/
theorem toFun_eq_zero : S.toFun B = 0 := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have := isOpenPosMeasure_frameVolume hf
  have hP := SliceTerm.isConnection (P := S) hB
  have hc : Continuous fun x => ∑ i, ‖S.toFun B i x‖ ^ 2 :=
    continuous_finsetSum _ fun i _ => (hP i).1.continuous.norm.pow 2
  have h1 := (integral_eq_zero_iff_of_nonneg (fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1
      (le_antisymm ((h.integral_sq_le hB).trans_eq (by rw [sub_self, mul_zero]))
        (integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _))
  have h2 := (hc.ae_eq_iff_eq _ continuous_const).1 h1
  funext i x
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖S.toFun B i x‖).1
    (congrFun h2 x) i (Finset.mem_univ i)
  simpa using h3

/-- **The Hessian at a peak** is not positive. -/
theorem inner_operator_nonpos [T2Space N] [Fintype G] (ht : IsTwist f q)
    (v : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f))) :
    ⟪S.operator hB v, v⟫ ≤ 0 := by
  refine (denseRange_smoothForm (he := hf) ht).induction_on (p := fun v => ⟪S.operator hB v, v⟫ ≤ 0)
    v (isClosed_le ((S.operator hB).continuous.inner continuous_id) continuous_const) fun w => ?_
  have ha := isConnection_succ w.2
  set a : Fin 3 → N → ℍ[ℝ] := fun i => components w.1 i.succ
  have h1 : ⟪S.operator hB (smoothForm hf q w), smoothForm hf q w⟫ =
      ∫ x, ∑ i, ⟪S.deriv B a i x, a i x⟫ ∂frameVolume f := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_operator (S := S) ht hB w.2 (coeFn_smoothForm w), coeFn_smoothForm w]
      with x h3 h4
    refine (congrArg₂ (fun a b : FormSpace => ⟪a, b⟫) h3 h4).trans ?_
    rw [PiLp.inner_apply, Fin.sum_univ_succ]
    simp [formDeriv, selfDualForm, a, components]
  have h2 := S.hasDerivAt_integral_inner_line hB ha 0
  rw [zero_smul, add_zero] at h2
  rw [h1]
  have h3 := nonneg_of_hasDerivAt_of_nonneg
    (f := fun t : ℝ => S.function B - S.function (B + t • a))
    (fun t => (S.hasDerivAt_function_line hB ha t).const_sub _) h2.neg (by simp) fun t =>
      sub_nonneg.2 (h.function_le ((hB.line ha).isConnection t))
  linarith

end FurtherProofs.PropertyP.SliceTerm.IsPeak
