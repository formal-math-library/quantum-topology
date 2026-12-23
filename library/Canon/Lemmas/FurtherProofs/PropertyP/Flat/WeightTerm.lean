/-
The zeroth order term that a weight adds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTime
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndField
import Canon.Lemmas.FurtherProofs.PropertyP.SlowNeck.TwistedFarChange

/-!
# The zeroth order term that a weight adds
-/

open Set MeasureTheory Manifold Filter
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ENNReal
open ContinuousLinearMap (adjoint)
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}

/-- The differential of an exhaustion is bounded. -/
theorem IsExhaustion.memLp_top_weight (hτ : IsExhaustion e τ) (he : IsLocalFrameOn I E ∞ e univ)
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (γ : Fin 4 → V →L[ℝ] W) (δ : ℝ) :
    MemLp (fun x => δ • symbolAt e γ τ x) ∞ (frameVolume e) := by
  obtain ⟨B, hB⟩ := hτ.exists_bound
  have hd : ∀ i, Continuous (frameDeriv e i τ) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hτ.contMDiff
      (by simp)
  have h1 : MemLp (symbolAt e γ τ) ∞ (frameVolume e) := by
    refine memLp_top_of_bound (continuous_finsetSum _ fun i _ =>
      (hd i).smul continuous_const).aestronglyMeasurable (∑ i, B * ‖γ i‖) (ae_of_all _ fun x => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB x i) (norm_nonneg _)
  exact h1.const_smul δ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The differential of an invariant exhaustion is compatible with the actions. -/
theorem IsExhaustion.isTwistedField_weight (hτ : IsExhaustion e τ) (ht : IsTwist e q)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (δ : ℝ) :
    IsTwistedField (fun x => δ • symbolAt e deformationSymbol τ x) (twistForm q) imaginaryForms
      (twistForm q) imaginaryForms := by
  have h := isTwistedField_symbolAt ht ht.isTwistedSymbol_deformationSymbol hτ.contMDiff hτG
  exact ⟨fun x v hv => imaginaryForms.smul_mem δ (h.mem x v hv), fun g x v => by
    rw [_root_.smul_apply, _root_.smul_apply, map_smul, h.smul]⟩

/-- The part of order zero which belongs to the weight `exp (δ τ)`. -/
def weightTerm (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ) (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (δ : ℝ) :
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  twistedField (frameVolume e) _ (hτ.memLp_top_weight he deformationSymbol δ)
    (hτ.isTwistedField_weight ht hτG δ)

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
  [MulAction G N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

namespace IsProductEnd

variable (h : IsProductEnd G f e τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
  (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f q)
  (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x)

/-- On the slices of an end the part of order zero which belongs to the weight is a number. -/
theorem hasSliceLimit_weightTerm_of_eq {σ : M → ℝ} (hσ : IsExhaustion e σ)
    (hσG : ∀ (g : G) (x : M), σ (g • x) = σ x) (hc : Continuous τ) (hστ : ∀ x, 0 < τ x → σ x = τ x)
    (δ : ℝ) : h.HasSliceLimit hf he ht ht' (weightTerm ht he hσ hσG δ)
      (δ • ContinuousLinearMap.id ℝ _) := by
  have hk : MemLp (fun _ : N => δ • ContinuousLinearMap.id ℝ FormSpace) ∞ (frameVolume f) :=
    memLp_top_const (δ • ContinuousLinearMap.id ℝ FormSpace)
  have hkr : IsTwistedField (fun _ : N => δ • ContinuousLinearMap.id ℝ FormSpace)
      (twistForm q) imaginaryForms (twistForm q) imaginaryForms :=
    ⟨fun y v hv => imaginaryForms.smul_mem δ hv, fun g y v =>
      (map_smul (twistForm q g) δ v).symm⟩
  have h1 := h.hasSliceLimit_twistedField hf he ht ht' (hσ.memLp_top_weight he _ δ)
    (hσ.isTwistedField_weight ht hσG δ) continuous_const hk hkr (fun y v w => by
      simp [real_inner_smul_left, real_inner_smul_right]) fun ε hε => ⟨0, fun x hx => ?_⟩
  · have h2 : twistedField (frameVolume f) _ hk hkr = δ • ContinuousLinearMap.id ℝ _ := by
      ext1 v
      refine Subtype.ext (Lp.ext ?_)
      filter_upwards [coeFn_twistedField hk hkr v, Lp.coeFn_smul δ v.1] with y h2 h3
      exact h2.trans h3.symm
    rwa [h2] at h1
  · obtain ⟨y, hy⟩ := h.exists_eq hx
    have h2 : j.symm x = (τ x, y) := by
      rw [← hy, j.left_inv (h.mem_source (by exact hy.symm ▸ hx)), hy]
    have h3 : ∀ k, frameDeriv e k σ x = R y 0 k := fun k => by
      have h3 := h.isProductPart.frameDeriv_time (p := (τ x, y)) hx k
      have h4 : σ =ᶠ[𝓝 x] τ := by
        filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hx] with z hz using hστ z hz
      rw [hy] at h3
      rw [← h3, frameDeriv, frameDeriv, h4.mfderiv_eq]
      rfl
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_
    refine (le_of_eq ?_).trans (mul_nonneg hε.le (norm_nonneg v))
    rw [norm_eq_zero, _root_.sub_apply, sub_eq_zero, h2]
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, symbolAt, FunLike.coe_sum,
      Finset.sum_apply, map_smul, map_sum, h3, formTurn_deformationSymbol (h.turn_mem y)]
    simp only [Finset.smul_sum (r := R y 0 _), smul_smul (R y 0 _)]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, sum_row_mul_row (h.turn_mem y), ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, deformationSymbol_zero]
    rfl

/-- On the slices the part of order zero which belongs to the weight is a number. -/
theorem hasSliceLimit_weightTerm (δ : ℝ) : h.HasSliceLimit hf he ht ht'
    (weightTerm ht he hτ hτG δ) (δ • ContinuousLinearMap.id ℝ _) :=
  h.hasSliceLimit_weightTerm_of_eq hf he ht ht' hτ hτG hτ.contMDiff.continuous (fun _ _ => rfl) δ

end IsProductEnd

end FurtherProofs.PropertyP
