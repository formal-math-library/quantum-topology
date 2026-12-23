/-
The linearised equation of anti-self-duality at nearby connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.ValueDeriv
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Change
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Decay

/-!
# The linearised equation at nearby connections

The linearised equations at two bounded connections differ by an operator whose norm is at most a
multiple of the norm in `L⁴` of the difference of the connections.  If this norm is finite, the
operator is compact.  So the Fredholm property and the index are the same.

## Main definition

* `FurtherProofs.InstantonKnot.Perturbation.linearBound`: the constant.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.norm_sliceDeriv_sub_le_of_near`: the bound.
* `FurtherProofs.InstantonKnot.Perturbation.isCompactOperator_sliceDeriv_sub`: compactness.
-/

open scoped Manifold ContDiff ENNReal NNReal
open MeasureTheory Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace eLpNorm_mul_le_two enorm_formBracket_le
  exists_isCompact_eLpNorm_compl_le formBracket)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.Perturbation

/-- An operator which is near compact operators is compact. -/
private theorem isCompactOperator_of_norm_sub_le {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {L : X →L[ℝ] Y}
    (k : ℝ≥0) (h : ∀ δ : ℝ≥0, 0 < δ → ∃ K : X →L[ℝ] Y, IsCompactOperator K ∧
      ‖L - K‖ ≤ (k * δ : ℝ≥0)) : IsCompactOperator L := by
  refine isClosed_setOfPred_isCompactOperator.closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_)
  lift ε to ℝ≥0 using hε.le
  obtain ⟨K, hK, hLK⟩ := h (ε / (k + 1)) (div_pos hε (by positivity))
  refine ⟨K, hK, (dist_eq_norm L K).trans_lt (hLK.trans_lt ?_)⟩
  rw [NNReal.coe_lt_coe, mul_div_left_comm]
  exact mul_lt_of_lt_one_right hε ((div_lt_one (by positivity)).2 (lt_add_one k))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {P : Perturbation F} {A B : M → FormSpace} {C : ℝ≥0}

variable (P C) in
/-- The constant of the linearised equation as a function of the connection. -/
def linearBound : ℝ≥0 := (32 + P.majorant.bound ^ 2) * C

/-- An operator of order zero which takes smooth forms to the difference of the linearised equations
at two connections. -/
private def IsDifference (P : Perturbation F) (A B : M → FormSpace)
    (b : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) : Prop :=
  ∀ (K : F.imaginaryForms.jets) (v : M → ImaginaryForm 4), F.imaginaryForms.IsJet K.1 v →
    ∀ᵐ x ∂T.volume, toForm (b (F.imaginaryForms.jetValue K) x) =
      formBracket (B x - A x) (toForm (v x)) +
        (P.deriv B (fun y => toForm (v y)) x - P.deriv A (fun y => toForm (v y)) x)

variable (hA : F.IsConnection A) (hB : F.IsConnection B) (hA' : ∃ K, ∀ x, ‖A x‖ ≤ K)
  (hB' : ∃ K, ∀ x, ‖B x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C)

/-- The difference of the linearised equations has order zero. -/
private theorem exists_isDifference : ∃ b, IsDifference P A B b ∧
    P.sliceDeriv hB hB' hC 0 - P.sliceDeriv hA hA' hC 0 = b ∘L F.imaginaryForms.jetValue := by
  obtain ⟨hA1, h1⟩ := P.exists_sliceDeriv_eq hA hC hA'
  obtain ⟨hB1, h2⟩ := P.exists_sliceDeriv_eq hB hC hB'
  refine ⟨fieldMulL T.volume _ hB1 + P.valueDeriv hB hC -
    (fieldMulL T.volume _ hA1 + P.valueDeriv hA hC), fun K v hK => ?_, ?_⟩
  · set f := F.imaginaryForms.jetValue K
    have hf : f =ᵐ[T.volume] v := hK.fst_ae_eq
    filter_upwards [Lp.coeFn_sub (fieldMulL T.volume _ hB1 f + P.valueDeriv hB hC f)
      (fieldMulL T.volume _ hA1 f + P.valueDeriv hA hC f), Lp.coeFn_add (fieldMulL T.volume _ hB1 f)
      (P.valueDeriv hB hC f), Lp.coeFn_add (fieldMulL T.volume _ hA1 f) (P.valueDeriv hA hC f),
      coeFn_fieldMulL hB1 f, coeFn_fieldMulL hA1 f, P.toForm_valueDeriv hB hC hK,
      P.toForm_valueDeriv hA hC hK, hf] with x e1 e2 e3 e4 e5 e6 e7 e8
    refine (congrArg toForm e1).trans ?_
    rw [Pi.sub_apply, e2, e3, Pi.add_apply, Pi.add_apply, map_sub, map_add, map_add, e4, e5, e6, e7,
      toForm_imaginaryBracket, toForm_imaginaryBracket, toForm_imaginaryPart (hA.2 x),
      toForm_imaginaryPart (hB.2 x), e8, map_sub, sub_apply]
    abel
  · rw [h1, h2]
    exact (add_sub_add_left_eq_sub _ _ _).trans (ContinuousLinearMap.sub_comp _ _ _).symm

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
include hA hB hC in
/-- **The difference in the mean** on a set. -/
private theorem IsDifference.eLpNorm_le
    {b : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (h : IsDifference P A B b) {K : F.imaginaryForms.jets} {v : M → ImaginaryForm 4}
    (hK : F.imaginaryForms.IsJet K.1 v) (U : Set M) :
    eLpNorm (b (F.imaginaryForms.jetValue K)) 2 (T.volume.restrict U) ≤
      (32 * eLpNorm (fun x => B x - A x) 4 (T.volume.restrict U) + P.majorant.bound *
        eLpNorm (P.majorant.toFun fun y => ‖B y - A y‖ₑ) 4 (T.volume.restrict U)) *
          (C * ‖K‖ₑ) := by
  have hw : F.IsConnection (B - A) := ⟨hB.1.sub hA.1, fun x i => by simp [hA.2 x i, hB.2 x i]⟩
  have hv : F.IsConnection fun x => toForm (v x) := QuaternionBundle.isConnection_toForm hK.isSmooth
  have mw : Measurable fun x => ‖B x - A x‖ₑ := hw.1.stronglyMeasurable.enorm
  have mv : Measurable fun x => ‖toForm (v x)‖ₑ := hv.1.stronglyMeasurable.enorm
  have nw := P.majorant.measurable mw
  have nv := P.majorant.measurable mv
  have h1 : eLpNorm (fun x => ‖toForm (v x)‖ₑ) 4 T.volume ≤ C * ‖K‖ₑ := by
    refine (eLpNorm_congr_enorm_ae ?_).trans_le (hC K)
    filter_upwards [hK.fst_ae_eq] with x hx
    rw [enorm_eq_self, toForm.enorm_map, ← hx]
    rfl
  have h2 : ∀ᵐ x ∂T.volume, ‖b (F.imaginaryForms.jetValue K) x‖ₑ ≤
      32 * (‖B x - A x‖ₑ * ‖toForm (v x)‖ₑ) + P.majorant.toFun (fun y => ‖B y - A y‖ₑ) x *
        P.majorant.toFun (fun y => ‖toForm (v y)‖ₑ) x := by
    filter_upwards [h K v hK] with x hx
    have h3 := P.enorm_deriv_sub_le x hA hv hw
    rw [add_sub_cancel] at h3
    rw [← toForm.enorm_map, hx]
    exact (enorm_add_le _ _).trans (add_le_add (enorm_formBracket_le _ _) h3)
  set μ := T.volume.restrict U
  have hU (f : M → ℝ≥0∞) : eLpNorm f 4 μ ≤ eLpNorm f 4 T.volume :=
    eLpNorm_mono_measure f Measure.restrict_le_self
  refine (eLpNorm_mono_enorm_ae (ae_restrict_of_ae h2)).trans ((eLpNorm_add_le
    ((mw.mul mv).const_mul _).aestronglyMeasurable (nw.mul nv).aestronglyMeasurable
      one_le_two).trans ?_)
  have h3 : eLpNorm (fun x => 32 * (‖B x - A x‖ₑ * ‖toForm (v x)‖ₑ)) 2 μ ≤
      32 * (eLpNorm (fun x => B x - A x) 4 μ * (C * ‖K‖ₑ)) :=
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := 32) (ae_of_all _ fun x => by
      simp only [enorm_eq_self]; rfl) 2).trans (mul_le_mul_right
        ((eLpNorm_mul_le_two mw.aemeasurable mv.aemeasurable).trans
          (mul_le_mul' (eLpNorm_enorm _).le ((hU _).trans h1))) _)
  have h4 := (eLpNorm_mul_le_two (μ := μ) nw.aemeasurable nv.aemeasurable).trans (mul_le_mul' le_rfl
    ((hU _).trans ((P.majorant.eLpNorm_le mv (by norm_num)).trans (mul_le_mul_right h1 _))))
  exact (add_le_add h3 h4).trans_eq (by ring)

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The norm of an operator in terms of smooth forms. -/
private theorem norm_le_of_isJet {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    {c : ℝ≥0} (h : ∀ K v, F.imaginaryForms.IsJet K.1 v →
      eLpNorm (L K) 2 T.volume ≤ c * ‖K‖ₑ) : ‖L‖ ≤ c := by
  refine L.opNorm_le_bound c.2 fun K => MetricBundle.jets_induction
    (isClosed_le L.continuous.norm (continuous_const.mul continuous_norm)) (fun K v _ hK => ?_) K
  have h1 : ‖L K‖ₑ ≤ c * ‖K‖ₑ := (Lp.enorm_def _).trans_le (h K v hK)
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h1
  exact h1

/-- **The linearised equation at nearby connections.** -/
theorem norm_sliceDeriv_sub_le_of_near {δ : ℝ≥0}
    (h : eLpNorm (fun x => B x - A x) 4 T.volume ≤ δ) :
    ‖P.sliceDeriv hB hB' hC 0 - P.sliceDeriv hA hA' hC 0‖ ≤ P.linearBound C * δ := by
  obtain ⟨b, hb, hD⟩ := exists_isDifference (P := P) hA hB hA' hB' hC
  rw [hD, ← NNReal.coe_mul]
  refine norm_le_of_isJet fun K v hK => ?_
  have h1 := hb.eLpNorm_le hA hB hC hK univ
  rw [Measure.restrict_univ] at h1
  have h2 := (P.majorant.eLpNorm_le (hB.1.sub hA.1).stronglyMeasurable.enorm
    (p := 4) (by norm_num)).trans (mul_le_mul_right ((eLpNorm_enorm _).trans_le h) _)
  refine h1.trans ((mul_le_mul_left (add_le_add (mul_le_mul_right h _)
    (mul_le_mul_right h2 _)) _).trans_eq ?_)
  rw [linearBound]
  push_cast
  ring

omit [BoundarylessManifold I M] in
/-- Averages of functions of class `L⁴` are small outside a compact set. -/
private theorem exists_isCompact_eLpNorm_majorant_le {f : M → ℝ≥0∞} (hf : Measurable f)
    (h : eLpNorm f 4 T.volume ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ S, IsCompact S ∧
      eLpNorm (P.majorant.toFun f) 4 (T.volume.restrict Sᶜ) ≤ ε := by
  have h1 : eLpNorm (P.majorant.toFun f) 4 T.volume < ⊤ :=
    (P.majorant.eLpNorm_le hf (by norm_num)).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top h.lt_top)
  have hm := P.majorant.measurable hf
  have h2 : ∀ᵐ x ∂T.volume, ‖(P.majorant.toFun f x).toReal‖ₑ = P.majorant.toFun f x := by
    have h3 := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top four_ne_zero ENNReal.ofNat_ne_top h1
    filter_upwards [ae_lt_top (hm.enorm.pow_const _) h3.ne] with x hx
    rw [enorm_eq_self] at hx
    exact (Real.enorm_of_nonneg ENNReal.toReal_nonneg).trans
      (ENNReal.ofReal_toReal fun h4 => hx.ne (by simp [h4]))
  have h3 : MemLp (fun x => (P.majorant.toFun f x).toReal) 4 T.volume :=
    ⟨hm.ennreal_toReal.aestronglyMeasurable, (eLpNorm_congr_enorm_ae (h2.mono fun x hx =>
      hx.trans (enorm_eq_self _).symm)).trans_lt h1⟩
  obtain ⟨S, hS, hSε⟩ := exists_isCompact_eLpNorm_compl_le h3 four_ne_zero (by simp) hε
  refine ⟨S, hS, (eLpNorm_congr_enorm_ae ?_).trans_le hSε⟩
  exact ae_restrict_of_ae (h2.mono fun x hx => (enorm_eq_self _).trans hx.symm)

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- Multiplication with the indicator of a measurable set. -/
private theorem exists_cut {S : Set M} (hS : MeasurableSet S) :
    ∃ χ : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume,
      ∀ f, χ f =ᵐ[T.volume] S.indicator f := by
  have h : MemLp (S.indicator fun _ => ContinuousLinearMap.id ℝ (ImaginaryForm 4)) ⊤ T.volume :=
    memLp_top_of_bound (aestronglyMeasurable_const.indicator hS) 1 (ae_of_all _ fun x =>
      (norm_indicator_le_norm_self _ _).trans ContinuousLinearMap.norm_id_le)
  refine ⟨fieldMulL T.volume _ h, fun f => (coeFn_fieldMulL h f).trans (ae_of_all _ fun x => ?_)⟩
  by_cases hx : x ∈ S <;> simp [hx]

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- Derivatives in the directions of two forms which agree on the set on which the averages
depend. -/
theorem deriv_congr {S L : Set M} (hL : ∀ f h : M → ℝ≥0∞, EqOn f h L →
      EqOn (P.majorant.toFun f) (P.majorant.toFun h) S) {a b : M → FormSpace}
    (hA : F.IsConnection A) (ha : F.IsConnection a) (hb : F.IsConnection b) (h : EqOn a b L) {x : M}
    (hx : x ∈ S) : P.deriv A a x = P.deriv A b x := by
  have h1 := P.enorm_deriv_le x hA (ha.sub hb)
  rw [hL _ (fun _ => 0) (fun y hy => by rw [Pi.sub_apply, h hy, sub_self, enorm_zero]) hx,
    show P.majorant.toFun (fun _ => 0) x = 0 by
      simpa using congrFun (P.majorant.smul 0 (f := fun _ => 0) measurable_const) x,
    nonpos_iff_eq_zero, enorm_eq_zero] at h1
  have h2 := P.deriv_add hA (ha.sub hb) hb
  rw [sub_add_cancel] at h2
  rw [h2, Pi.add_apply, h1, zero_add]

section Cut

variable {b χ : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} {S : Set M}

include hA hB in
/-- On a compact set the difference is a compact operator. -/
private theorem IsDifference.isCompactOperator (hb : IsDifference P A B b) (hS : IsCompact S)
    (hχ : ∀ f, χ f =ᵐ[T.volume] S.indicator f) :
    IsCompactOperator ((χ ∘L b) ∘L F.imaginaryForms.jetValue) := by
  obtain ⟨L, hL, hPL⟩ := P.exists_isCompact hS
  obtain ⟨θ, hθ, hc, hθ1⟩ := T.exists_isBoundedCutoff (hS.union hL)
  have e (K : F.imaginaryForms.jets) : χ (b (F.imaginaryForms.jetValue K)) =
      χ (b (F.imaginaryForms.jetValue (F.imaginaryForms.jetSmul hθ K))) := by
    refine MetricBundle.jets_induction
      (P := fun K => χ (b (F.imaginaryForms.jetValue K)) =
        χ (b (F.imaginaryForms.jetValue (F.imaginaryForms.jetSmul hθ K))))
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun K v _ hK => Lp.ext ?_) K
    have hK' := hK.smulJet hθ
    have hv := QuaternionBundle.isConnection_toForm hK.isSmooth
    have hv' := QuaternionBundle.isConnection_toForm hK'.isSmooth
    have hL : EqOn (fun y => toForm (v y)) (fun y => toForm (θ y • v y)) L := fun y hy => by
      simp only [(hθ1 y (.inr hy)).self_of_nhds, one_smul]
    filter_upwards [hχ (b (F.imaginaryForms.jetValue K)),
      hχ (b (F.imaginaryForms.jetValue (F.imaginaryForms.jetSmul hθ K))), hb K v hK,
      hb (F.imaginaryForms.jetSmul hθ K) _ hK'] with x h1 h2 h3 h4
    rw [h1, h2]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      refine toForm.injective ?_
      rw [h3, h4, deriv_congr hPL hB hv hv' hL hx, deriv_congr hPL hA hv hv' hL hx,
        (hθ1 x (.inl hx)).self_of_nhds, one_smul]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  exact (congrArg IsCompactOperator (funext e)).mpr
    ((F.imaginaryForms.isCompactOperator_jetValue_jetSmul hθ hc).clm_comp (χ ∘L b))

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
include hA hB hC in
/-- The difference outside a set. -/
private theorem IsDifference.norm_sub_le (hb : IsDifference P A B b) (hS : MeasurableSet S)
    (hχ : ∀ f, χ f =ᵐ[T.volume] S.indicator f) {δ : ℝ≥0}
    (h1 : eLpNorm (fun x => B x - A x) 4 (T.volume.restrict Sᶜ) ≤ δ)
    (h2 : eLpNorm (P.majorant.toFun fun y => ‖B y - A y‖ₑ) 4 (T.volume.restrict Sᶜ) ≤ δ) :
    ‖b ∘L F.imaginaryForms.jetValue - (χ ∘L b) ∘L F.imaginaryForms.jetValue‖ ≤
      ((32 + P.majorant.bound) * C * δ : ℝ≥0) := by
  refine norm_le_of_isJet fun K v hK => ?_
  set f := b (F.imaginaryForms.jetValue K)
  have h3 : f - χ f =ᵐ[T.volume] Sᶜ.indicator f := by
    filter_upwards [Lp.coeFn_sub f (χ f), hχ f] with x h4 h5
    rw [h4, Pi.sub_apply, h5]
    by_cases hx : x ∈ S <;> simp [hx]
  refine (eLpNorm_congr_ae h3).trans_le ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.compl]
  refine (hb.eLpNorm_le hA hB hC hK Sᶜ).trans ((mul_le_mul_left (add_le_add (mul_le_mul_right h1 _)
    (mul_le_mul_right h2 _)) _).trans_eq ?_)
  push_cast
  ring

include hA hB hC in
/-- The difference is near a compact operator if it is small outside a compact set. -/
private theorem IsDifference.exists_isCompactOperator (hb : IsDifference P A B b) (hS : IsCompact S)
    {δ : ℝ≥0} (h1 : eLpNorm (fun x => B x - A x) 4 (T.volume.restrict Sᶜ) ≤ δ)
    (h2 : eLpNorm (P.majorant.toFun fun y => ‖B y - A y‖ₑ) 4 (T.volume.restrict Sᶜ) ≤ δ) :
    ∃ K : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume, IsCompactOperator K ∧
      ‖b ∘L F.imaginaryForms.jetValue - K‖ ≤ ((32 + P.majorant.bound) * C * δ : ℝ≥0) := by
  obtain ⟨χ, hχ⟩ := exists_cut (T := T) hS.measurableSet
  exact ⟨(χ ∘L b) ∘L F.imaginaryForms.jetValue, hb.isCompactOperator hA hB hS hχ,
    hb.norm_sub_le hA hB hC hS.measurableSet hχ h1 h2⟩

end Cut

/-- **The linearised equations at two connections in one class** differ by a compact operator. -/
theorem isCompactOperator_sliceDeriv_sub (h : MemLp (fun x => B x - A x) 4 T.volume) :
    IsCompactOperator (P.sliceDeriv hB hB' hC 0 - P.sliceDeriv hA hA' hC 0) := by
  obtain ⟨b, hb, hD⟩ := exists_isDifference (P := P) hA hB hA' hB' hC
  rw [hD]
  refine isCompactOperator_of_norm_sub_le ((32 + P.majorant.bound) * C) fun δ hδ => ?_
  have hδ' : (0 : ℝ≥0∞) < δ := ENNReal.coe_pos.2 hδ
  obtain ⟨S₁, hS₁, h1⟩ := exists_isCompact_eLpNorm_compl_le h four_ne_zero ENNReal.ofNat_ne_top hδ'
  obtain ⟨S₂, hS₂, h2⟩ := exists_isCompact_eLpNorm_majorant_le (P := P)
    (hB.1.sub hA.1).stronglyMeasurable.enorm ((eLpNorm_enorm _).trans_lt h.2).ne hδ'
  exact hb.exists_isCompactOperator hA hB hC (hS₁.union hS₂)
    ((eLpNorm_mono_measure _ (Measure.restrict_mono (compl_subset_compl.2 subset_union_left)
      le_rfl)).trans h1)
    ((eLpNorm_mono_measure _ (Measure.restrict_mono (compl_subset_compl.2 subset_union_right)
      le_rfl)).trans h2)

end FurtherProofs.InstantonKnot.Perturbation
