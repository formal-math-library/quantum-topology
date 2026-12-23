/-
The size of the derivative of a slice term at a peak.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.PeakOperator

/-!
# The size of the derivative at a peak

At a peak the distance from the largest value bounds the square of the gradient.  So the second
derivative of the function bounds the square of the derivative of the gradient.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.inner_operator_eq`: the quadratic form of the derivative.
* `FurtherProofs.PropertyP.SliceTerm.IsPeak.norm_operator_sq_le`: the bound at a peak.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E ∞ f univ}
  {S : SliceTerm hf q} {B a : Fin 3 → N → ℍ[ℝ]} {δ : ℝ}

/-- **The derivative of the gradient at a peak** is bounded by the second derivative. -/
theorem IsPeak.integral_sq_deriv_le (h : S.IsPeak B δ) (hB : IsConnection J q B)
    (ha : IsConnection J q a) : 2 * ∫ y, ∑ i, ‖S.deriv B a i y‖ ^ 2 ∂frameVolume f ≤
      δ * -∫ y, ∑ i, ⟪S.deriv B a i y, a i y⟫ ∂frameVolume f := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have : IsFiniteMeasure (frameVolume f) := CompactSpace.isFiniteMeasure
  have hp := S.isConnectionPath (hB.line ha)
  have hd := S.isConnectionPath_deriv (hB.line ha) ha.path
  have h1 := hp.hasDerivAt_integral_inner (μ := frameVolume f) hp
  have h2 := hp.hasDerivAt_integral_inner (μ := frameVolume f) hd 0
  simp only [S.deriv_toFun_line hB ha] at h1 h2
  have h3 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => δ * (S.function B - S.function (B + t • a)) -
      ∫ y, ∑ i, ⟪S.toFun (B + t • a) i y, S.toFun (B + t • a) i y⟫ ∂frameVolume f)
      (δ * -(∫ y, ∑ i, ⟪S.toFun (B + t • a) i y, a i y⟫ ∂frameVolume f) -
        2 * ∫ y, ∑ i, ⟪S.toFun (B + t • a) i y, S.deriv (B + t • a) a i y⟫ ∂frameVolume f) t :=
    fun t => by
      refine ((((S.hasDerivAt_function_line hB ha t).const_sub _).const_mul δ).sub
        (h1 t)).congr_deriv ?_
      simp only [real_inner_comm (S.toFun _ _ _) (S.deriv _ _ _ _), two_mul]
  have h4 := ((S.hasDerivAt_integral_inner_line hB ha 0).neg.const_mul δ).sub (h2.const_mul 2)
  have h5 := nonneg_of_hasDerivAt_of_nonneg h3 h4 (by simp [h.toFun_eq_zero hB]) fun t =>
    sub_nonneg.2 (by
      simpa only [real_inner_self_eq_norm_sq] using h.integral_sq_le ((hB.line ha).isConnection t))
  simpa [h.toFun_eq_zero hB] using h5

variable [T2Space N] [Fintype G]

/-- **The quadratic form of the derivative** at a smooth form. -/
theorem inner_operator_eq (S : SliceTerm hf q) (ht : IsTwist f q) (hB : IsConnection J q B)
    {w : N → FormSpace} (hw : w ∈ smoothTwisted (twistForm q) imaginaryForms hf)
    {x : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f))}
    (hx : x.1 =ᵐ[frameVolume f] w) : ⟪S.operator hB x, x⟫ =
      ∫ y, ∑ i : Fin 3, ⟪S.deriv B (fun i => components w i.succ) i y, components w i.succ y⟫
        ∂frameVolume f := by
  refine integral_congr_ae ?_
  filter_upwards [coeFn_operator (S := S) ht hB hw hx, hx] with y h1 h2
  refine (congrArg₂ (fun a b : FormSpace => ⟪a, b⟫) h1 h2).trans ?_
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp [formDeriv, selfDualForm, components]

/-- **The derivative at a peak** is a small negative operator. -/
theorem IsPeak.norm_operator_sq_le (h : S.IsPeak B δ) (ht : IsTwist f q) (hB : IsConnection J q B)
    (x : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f))) :
    ‖S.operator hB x‖ ^ 2 ≤ δ * -⟪S.operator hB x, x⟫ := by
  have hK := (S.operator hB).continuous
  refine (denseRange_smoothForm (he := hf) ht).induction_on x
    (isClosed_le (hK.norm.pow 2) (continuous_const.mul (hK.inner continuous_id).neg)) fun w => ?_
  have hw := coeFn_smoothForm w
  have h1 : ‖S.operator hB (smoothForm hf q w)‖ ^ 2 =
      ∫ y, ∑ i, ‖S.deriv B (fun i => components w.1 i.succ) i y‖ ^ 2 ∂frameVolume f := by
    rw [← real_inner_self_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_operator (S := S) ht hB w.2 hw] with y h1
    refine (congrArg₂ (fun a b : FormSpace => ⟪a, b⟫) h1 h1).trans ?_
    rw [real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    simp [formDeriv, selfDualForm]
  have h2 := h.integral_sq_deriv_le hB (isConnection_succ w.2)
  rw [S.inner_operator_eq ht hB w.2 hw, h1]
  have h3 : 0 ≤ ∫ y, ∑ i, ‖S.deriv B (fun i => components w.1 i.succ) i y‖ ^ 2 ∂frameVolume f :=
    integral_nonneg fun y => by positivity
  linarith

end FurtherProofs.PropertyP.SliceTerm
