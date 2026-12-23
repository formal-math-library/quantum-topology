/-
The linearised equation at the connection zero with a small slice term on a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.WeightedIndex
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.GradientBound
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ConnectionIndex
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceLinearization
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.SecondVariation
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.ProductEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.TorusEnds

/-!
# Small slice terms at the connection zero

The derivative at the connection zero of a slice term whose function is not negative is an operator
on the slices which is not negative.  So on a product end a small term of this kind which removes
the kernel on the slices makes the linearised equation bijective, if it is injective, and the
deformation operators with a small weight are bijective.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.HasGradientBound.inner_operator_nonneg`,
  `FurtherProofs.PropertyP.SliceTerm.HasGradientBound.norm_operator_le`: the derivative at zero.
* `FurtherProofs.PropertyP.IsProductEnd.exists_forall_bijective_of_isLinearization`: the operator.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed (symmOps perturbed perturbed_apply)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
  {G : Type*} [Group G] [MulAction G N] [Fintype G] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ} {S : SliceTerm hf q}
  {C : ℝ}

namespace SliceTerm

/-- The scalar product with the derivative of the term. -/
theorem inner_operator_smoothForm {A : Fin 3 → N → ℍ[ℝ]} (ht' : IsTwist f q)
    (hA : IsConnection J q A) (w v : ↥(smoothTwisted (twistForm q) imaginaryForms hf)) :
    ⟪S.operator hA (smoothForm hf q w), smoothForm hf q v⟫ =
      ∫ y, ∑ i : Fin 3, ⟪S.deriv A (fun i => components w.1 i.succ) i y,
        components v.1 i.succ y⟫ ∂frameVolume f := by
  refine integral_congr_ae ?_
  filter_upwards [coeFn_operator (S := S) ht' hA w.2 (coeFn_smoothForm w), coeFn_smoothForm v]
    with y h1 h2
  refine (congrArg₂ (fun a b : FormSpace => ⟪a, b⟫) h1 h2).trans ?_
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp [formDeriv, selfDualForm, components]

/-- The derivative of a multiple of the term. -/
theorem smul_operator {A : Fin 3 → N → ℍ[ℝ]} (ht' : IsTwist f q) (hA : IsConnection J q A) (c : ℝ) :
    (c • S).operator hA = c • S.operator hA := by
  refine DFunLike.coe_injective ((denseRange_smoothForm (he := hf) ht').equalizer
    ((c • S).operator hA).continuous (c • S.operator hA).continuous (funext fun w => ?_))
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_operator (S := c • S) ht' hA w.2 (coeFn_smoothForm w),
    coeFn_operator (S := S) ht' hA w.2 (coeFn_smoothForm w),
    Lp.coeFn_smul c (S.operator hA (smoothForm hf q w)).1] with y h1 h2 h3
  refine h1.trans (Eq.trans ?_ (h3.trans (congrArg (c • ·) h2)).symm)
  exact selfDualForm_smul c _ y

/-- **The derivative at the connection zero** of a term whose function is not negative. -/
theorem HasGradientBound.inner_operator_nonneg (h : S.HasGradientBound C) (ht' : IsTwist f q)
    (v : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f))) :
    0 ≤ ⟪S.operator (isConnection_zero J) v, v⟫ := by
  refine (denseRange_smoothForm (he := hf) ht').induction_on
    (p := fun v => 0 ≤ ⟪S.operator (isConnection_zero J) v, v⟫) v
    (isClosed_le continuous_const ((S.operator _).continuous.inner continuous_id)) fun w => ?_
  rw [inner_operator_smoothForm ht']
  exact h.integral_inner_deriv_nonneg (isConnection_zero _) S.function_zero (isConnection_succ w.2)

/-- The norm of the derivative at the connection zero. -/
theorem HasGradientBound.norm_operator_le (h : S.HasGradientBound C) (hC : 0 ≤ C)
    (ht' : IsTwist f q) : ‖S.operator (isConnection_zero J)‖ ≤ C / 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine (denseRange_smoothForm (he := hf) ht').induction_on
    (p := fun v => ‖S.operator (isConnection_zero J) v‖ ≤ C / 2 * ‖v‖) v
    (isClosed_le (S.operator _).continuous.norm (continuous_const.mul continuous_norm)) fun w => ?_
  have h1 := norm_sq_eq_integral (coeFn_operator (S := S) ht' (isConnection_zero J) w.2
    (coeFn_smoothForm w))
  have h2 := norm_sq_eq_integral (coeFn_smoothForm w)
  refine abs_le_of_sq_le_sq' ((h1.trans_le ?_).trans_eq ((mul_pow _ _ 2).trans
    (congrArg _ h2)).symm) (by positivity) |>.2
  have h3 := h.integral_sq_deriv_zero_le (isConnection_succ w.2)
  have h4 : ∫ y, ∑ i : Fin 3, ‖components w.1 i.succ y‖ ^ 2 ∂frameVolume f ≤
      ∫ y, ‖w.1 y‖ ^ 2 ∂frameVolume f := by
    refine integral_mono_of_nonneg (.of_forall fun y => Finset.sum_nonneg fun i _ => sq_nonneg _)
      (((Lp.memLp _).integrable_norm_pow two_ne_zero).congr ((coeFn_smoothForm w).mono fun y hy =>
        congrArg (‖·‖ ^ 2) hy)) (.of_forall fun y => ?_)
    beta_reduce
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h5 : ∫ y, ‖S.formDeriv 0 w.1 y‖ ^ 2 ∂frameVolume f =
      ∫ y, ∑ i, ‖S.deriv 0 (fun i => components w.1 i.succ) i y‖ ^ 2 ∂frameVolume f := by
    refine integral_congr_ae (.of_forall fun y => ?_)
    beta_reduce
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    simp [formDeriv, selfDualForm]
  rw [h5]
  refine h3.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_)
  ring

end SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **Small slice terms at the connection zero.** -/
theorem IsProductEnd.exists_forall_bijective_of_isLinearization (h : IsProductEnd G f e τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (ht' : IsTwist f q) (h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ]))
    (hm : MemLp (deformationPotential he 0) ∞ (frameVolume e)) (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) {B : ℝ}
    (hB : ∀ x i j k, |structureFunction he i j k x| ≤ B)
    [PreconnectedSpace (MulAction.orbitRel.Quotient G M)] [Nonempty N]
    (hc : ∀ {F : Fin 4 → Fin 4 → M → ℍ[ℝ]}, IsClosedTwoForm he F →
      (∀ i l, HasCompactSupport (F i l)) →
      ∫ x, ∑ i : Fin 3, ⟪F 0 i.succ x, F (i + 1).succ (i + 2).succ x⟫ ∂frameVolume e = 0) :
    ∃ μ > (0 : ℝ), ∀ {S : SliceTerm hf q} {C : ℝ} {P : Perturbation (I := I) e q} {ρ : ℝ → ℝ}
      {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)},
      S.HasGradientBound C → 0 ≤ C → C ≤ μ →
      (∀ x, sliceOperator ht' hf x = 0 → S.operator (isConnection_zero J)
        (twistedValue (twistForm q) imaginaryForms hf x) = 0 → x = 0) →
      P.IsEndTerm S τ R j ρ → (∃ T, ∀ t, T < t → ρ t = 1) → IsLinearization he P 0 D →
      Function.Injective D → Function.Bijective D ∧ ∀ δ ∈ Ioc 0 μ,
        Function.Bijective (deformationOperator ht h0 hm +
          weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm q) imaginaryForms he) := by
  have := completeSpace_frameSobolevJets (V := FormSpace) hf
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms hf) :=
    (isClosed_twistedJets hf imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  obtain ⟨μ, hμ, h1⟩ := h.exists_forall_bijective hf he ht ht' h0 hm hτ hτG hB hc
  obtain ⟨μ', hμ', h2⟩ := exists_forall_apply_eq_zero (compactResolvent_sliceOperator ht' hf)
  obtain ⟨K₀, hK₀⟩ := h.exists_isSobolevPiece_univ hτ he
  refine ⟨min μ μ', lt_min hμ hμ', fun {S C P ρ D} hS hC0 hC hS0 hP hρ hD hDi => ?_⟩
  obtain ⟨L, hL, rfl⟩ := h.exists_hasSliceLimit_of_isLinearization ht ht' hτ hτG
    (hτ.isEmbedded he hK₀ q)
    (denseRange_smoothJet ht ht.isIsometricAction_twistForm.isTwistedProjection hτ) hB (h0 := h0)
    (hm0 := hm) hP hρ h0 (isConnection_zero J) (fun ε hε => ⟨0, fun x hx i => by simpa using hε.le⟩)
    hD
  rw [connectionTerm_zero, zero_add] at hL
  have hK := hS.inner_operator_nonneg ht'
  have hKn : ‖S.operator (isConnection_zero J)‖ ≤ min μ μ' :=
    (hS.norm_operator_le hC0 ht').trans (by linarith)
  have h3 := h1 L _ hL hK (hKn.trans (min_le_left _ _)) ((injective_iff_map_eq_zero _).2
    fun x hx => ?_) hDi
  · exact ⟨h3.1, fun δ hδ => h3.2 δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩⟩
  · have h4 := h2 _ (SliceTerm.operator_mem_symmOps ht' _) hK (hKn.trans (min_le_right _ _)) x hx
    have h5 := (perturbed_apply _ _ _ x).symm.trans hx
    rw [h4, add_zero] at h5
    exact hS0 x h5 h4

end FurtherProofs.PropertyP
