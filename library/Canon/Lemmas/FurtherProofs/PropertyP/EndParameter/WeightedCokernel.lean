/-
The cokernel of the deformation operator with an exponential weight.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndParameter.WeightFunction
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.ParameterOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Number.KaehlerCokernel

/-!
# The cokernel with an exponential weight

At a connection without self-dual curvature the forms which are orthogonal to the range of the
deformation operator with a small exponential weight have no function part.

## Main result

* `FurtherProofs.PropertyP.HasGap.ae_apply_zero_eq_zero`
-/

open Set MeasureTheory Manifold Filter
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {τ ρ : M → ℝ} {δ : ℝ≥0} {A : Fin 4 → M → ℍ[ℝ]}

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] in
/-- The part of order zero for the difference with a multiple of an exhaustion. -/
theorem IsWeightFunction.gradientTerm_sub_mul (hρ : IsWeightFunction e G ρ) (ht : IsTwist e q)
    (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (δ : ℝ) :
    gradientTerm ht he (hρ.sub_mul hτ hτG δ) =
      weightTerm ht he hτ hτG (-δ) + gradientTerm ht he hρ := by
  have hζ := hρ.sub_mul hτ hτG δ
  refine ContinuousLinearMap.ext fun f => Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_twistedField (hζ.memLp_top he) (hζ.isTwistedField ht) f,
    coeFn_twistedField (hτ.memLp_top_weight he deformationSymbol (-δ))
      (hτ.isTwistedField_weight ht hτG (-δ)) f, coeFn_twistedField (hρ.memLp_top he)
      (hρ.isTwistedField ht) f, Lp.coeFn_add (weightTerm ht he hτ hτG (-δ) f).1
      (gradientTerm ht he hρ f).1] with x h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ ((h4.trans (congrArg₂ (· + ·) h2 h3)).symm))
  have h5 : ∀ v, symbolAt e deformationSymbol (fun x => ρ x - δ * τ x) x v =
      (-δ • symbolAt e deformationSymbol τ x) v + symbolAt e deformationSymbol ρ x v := fun v => by
    simp only [symbolAt, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, Finset.smul_sum,
      ← Finset.sum_add_distrib, hρ.frameDeriv_sub_mul hτ]
    exact Finset.sum_congr rfl fun k _ => by module
  exact h5 _

/-- **The deformation operator with a weight is onto** if no form in the kernel of the formal
adjoint tends to zero after multiplication with the weight. -/
theorem IsWeightFunction.surjective_of_forall_eq_zero (hρ : IsWeightFunction e G ρ)
    (ht : IsTwist e q) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) {δ : ℝ} {N : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (htr : HasTranslations e τ) {S : ℝ≥0}
    (hS : ∀ J : ↥(frameSobolevJets FormSpace he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ‖J‖ₑ)
    (hF : (weightedDeformation ht hA hm hτ hτG δ + gradientTerm ht he hρ ∘L
      twistedValue (twistForm q) imaginaryForms he).IsFredholm)
    (hco : ∀ w : M → FormSpace, ContMDiff I 𝓘(ℝ, FormSpace) ∞ w →
      IsCarried (twistForm q) imaginaryForms w → (∀ x, deformationAdjointAt he A w x = 0) →
      Tendsto (fun x => Real.exp (ρ x - δ * τ x) • w x) (cocompact M) (𝓝 0) → w = 0) :
    Function.Surjective (weightedDeformation ht hA hm hτ hτG δ + gradientTerm ht he hρ ∘L
      twistedValue (twistForm q) imaginaryForms he) := by
  refine surjective_of_forall_inner_eq_zero hF (fun K => ⟨K, rfl⟩) fun v hv => ?_
  obtain ⟨w, hw, hwc, hvw, hw0, hlim⟩ := (hρ.sub_mul hτ hτG δ).exists_of_forall_inner_eq_zero ht hA
    hm hτ hN htr hS (v := v) fun K => by
      rw [hρ.gradientTerm_sub_mul ht hτ hτG δ]
      exact (congrArg (⟪v, ·⟫) (add_assoc _ _ _).symm).trans (hv K)
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [hvw, Lp.coeFn_zero FormSpace 2 (frameVolume e)] with x h1 h2
  rw [h1, hco w hw hwc hw0 hlim]
  exact (smul_zero _).trans h2.symm

/-- **The cokernel has no function part** if the weight is small. -/
theorem HasGap.ae_apply_zero_eq_zero {C₀ B : ℝ≥0} (hC₀ : HasGap (I := I) e q A C₀)
    (ht : IsTwist e q) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ)
    (hB : ∀ x i, |frameDeriv e i τ x| ≤ B) (hδ : C₀ * (4 * B * δ) < 1)
    (hF : ∀ i x, selfDualCurvature he A i x = 0) {N : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (htr : HasTranslations e τ) {S : ℝ≥0}
    (hS : ∀ J : ↥(frameSobolevJets FormSpace he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ‖J‖ₑ)
    {v : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hv : ∀ K, ⟪v, weightedDeformation ht hA hm hτ hτG δ K⟫ = 0) :
    ∀ᵐ x ∂frameVolume e, v.1 x 0 = 0 := by
  have h0 : IsWeightFunction e G fun _ => (0 : ℝ) :=
    ⟨contMDiff_const, ⟨0, fun x i => by rw [frameDeriv_fun_const, abs_zero]⟩, fun _ _ => rfl⟩
  have hζ := h0.sub_mul hτ hτG δ
  have h1 : gradientTerm ht he hζ = weightTerm ht he hτ hτG (-δ) := by
    refine (h0.gradientTerm_sub_mul ht hτ hτG δ).trans (add_eq_left.2 ?_)
    refine ContinuousLinearMap.ext fun f => Subtype.ext (Lp.ext ?_)
    filter_upwards [coeFn_twistedField (h0.memLp_top he) (h0.isTwistedField ht) f,
      Lp.coeFn_zero FormSpace 2 (frameVolume e)] with x h1 h2
    refine h1.trans (Eq.trans ?_ h2.symm)
    simp [symbolAt, frameDeriv_fun_const]
  obtain ⟨w, hw, hwc, hvw, hw0, hlim⟩ := hζ.exists_of_forall_inner_eq_zero ht hA hm hτ hN htr hS
    (v := v) fun K => by
      rw [h1]
      exact hv K
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ x, ‖w x 0‖ ≤ C * Real.exp (δ * τ x) := by
    obtain ⟨K, hK, hK1⟩ := mem_cocompact.1 (hlim.norm.eventually_le_const
      (norm_zero.trans_lt one_pos))
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      ((Real.continuous_exp.comp hζ.contMDiff.continuous).smul hw.continuous).continuousOn
    refine ⟨⟨max C 1, by positivity⟩, fun x => (PiLp.norm_apply_le (w x) 0).trans ?_⟩
    have h3 : ‖Real.exp (0 - δ * τ x) • w x‖ ≤ max C 1 := by
      by_cases hx : x ∈ K
      · exact (hC x hx).trans (le_max_left _ _)
      · exact (hK1 hx).trans (le_max_right _ _)
    have h4 : w x = Real.exp (δ * τ x) • Real.exp (0 - δ * τ x) • w x := by
      rw [smul_smul, ← Real.exp_add, zero_sub, add_neg_cancel, Real.exp_zero, one_smul]
    rw [h4, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  have h2 := hC₀.apply_zero_eq_zero hχ hτ hτG hB hδ hA hF hw hwc hw0 hC
  filter_upwards [hvw] with x hx
  rw [hx, PiLp.smul_apply, h2, smul_zero]

end FurtherProofs.PropertyP
