/-
The deformation operator with a weight and the linearised equation.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndParameter.Weight
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Weight
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.BasePoint
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Linearization

/-!
# The deformation operator with a weight

The deformation operator with the weight `exp (δ τ)` is the conjugate of the deformation operator
with this function.  It is almost complex linear, and the conjugate of the linearised equation is
its sum with the derivative of the perturbation.

## Main results

* `FurtherProofs.PropertyP.sliceDeriv_add_sub_weightedDeformation`: the linearised equation.
* `FurtherProofs.PropertyP.deformationOperator_expJets`: the conjugate.
* `FurtherProofs.PropertyP.isAlmostComplex_weightedDeformation`: complex structures.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {τ : M → ℝ} {δ : ℝ}

/-- Forms which are small with the weight. -/
theorem exists_expLp_eq (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x)
    (hδ : 0 ≤ δ) (f : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) {κ : ℝ≥0}
    (hf : eLpNorm (fun x => Real.exp (δ * τ x) • f.1 x) 2 (frameVolume e) ≤ κ) :
    ∃ a, expLp q hτ hτG hδ a = f ∧ ‖a‖ ≤ κ := by
  have hc : Continuous fun x => Real.exp (δ * τ x) := by
    have := hτ.contMDiff.continuous
    fun_prop
  have h1 : MemLp (fun x => Real.exp (δ * τ x) • f.1 x) 2 (frameVolume e) :=
    ⟨hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f.1), hf.trans_lt ENNReal.coe_lt_top⟩
  obtain ⟨f', hff', hf'⟩ := f.2
  refine ⟨⟨h1.toLp, fun x => Real.exp (δ * τ x) • f' x, ?_, fun x =>
    imaginaryForms.smul_mem _ (hf'.mem x), fun g x => ?_⟩, Subtype.ext (Lp.ext ?_), ?_⟩
  · filter_upwards [h1.coeFn_toLp, hff'] with x h2 h3
    rw [h2, h3]
  · rw [hf'.smul, hτG, map_smul]
  · filter_upwards [coeFn_lpSmul (hτ.isBoundedCutoff_exp hδ) h1.toLp, h1.coeFn_toLp] with x h2 h3
    refine h2.trans ?_
    rw [h3, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  · exact (Lp.norm_toLp _ h1).trans_le (ENNReal.toReal_le_coe_of_le_coe hf)

variable {P : Perturbation (I := I) e q} [BoundarylessManifold I M] [SigmaCompactSpace M]
  [T2Space M] [Fintype G] {A : Fin 4 → M → ℍ[ℝ]} {K₀ : ℝ≥0} (ht : IsTwist e q)
  (hA : IsConnection I q A) (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
  (hK₀ : IsEmbedded he q K₀) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
  (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x)

/-- The linearised equation with the weight is the deformation operator with the weight and the
derivative of the perturbation. -/
theorem sliceDeriv_add_sub_weightedDeformation :
    sliceDeriv P ht hA hm hK₀ hd 0 + weightTerm ht he hτ hτG (-δ) ∘L
      twistedValue (twistForm q) imaginaryForms he - weightedDeformation ht hA hm hτ hτG δ =
        perturbationDeriv P hA hK₀ ht hd 0 := by
  have h0 : (bracketMap hK₀ ht : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] _).flip 0 = 0 :=
    map_zero _
  rw [sliceDeriv, weightedDeformation, map_zero, h0, add_zero, smul_zero, add_zero]
  abel

omit [SigmaCompactSpace M] [T2Space M] [Fintype G] in
/-- The norm of the derivative of a perturbation. -/
theorem norm_perturbationDeriv_le :
    ‖perturbationDeriv P hA hK₀ ht hd 0‖ ≤ 4 * P.majorant.bound := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun K =>
    (norm_perturbationDeriv_apply_le hA hK₀ ht hd 0 K).trans
      (mul_le_mul_of_nonneg_left (Lp.norm_le_norm_of_ae_le ?_) (by positivity))
  filter_upwards [SeibergWitten.coeFn_jetValue he K.1] with x hx
  rw [hx]
  exact norm_fst_le (K.1.1 x)

include hτ hτG in
/-- The deformation operator is the linearised equation without perturbation. -/
theorem sliceDeriv_zero_eq_deformationOperator :
    sliceDeriv 0 ht hA hm hK₀ hd 0 = deformationOperator ht hA hm := by
  have h1 := sliceDeriv_add_sub_weightedDeformation (P := 0) (δ := 0) ht hA hm hK₀ hd hτ hτG
  have h2 := norm_perturbationDeriv_le (P := 0) ht hA hK₀ hd
  have h3 : (4 : ℝ) * ((0 : Perturbation (I := I) e q).majorant.bound : ℝ≥0) = 0 := mul_zero 4
  rw [h3, norm_le_zero_iff] at h2
  rw [h2, sub_eq_zero, weightedDeformation] at h1
  exact add_right_cancel h1

include hK₀ hd in
/-- **The deformation operator and the weight.** -/
theorem deformationOperator_expJets (hδ : 0 ≤ δ)
    (K : TwistedJets (twistForm q) imaginaryForms he) :
    deformationOperator ht hA hm (expJets ht he hτ hτG hδ K) =
      expLp q hτ hτG hδ (weightedDeformation ht hA hm hτ hτG δ K) := by
  have h1 := sliceDeriv_expJets (P := 0) ht hA hm hK₀ hd hτ hτG hδ (fun i x _ _ =>
    (smul_zero _).symm) 0 K
  rwa [sliceDeriv_zero_eq_deformationOperator ht hA hm hK₀ hd hτ hτG] at h1

/-- **The deformation operator with a weight is almost complex linear.** -/
theorem isAlmostComplex_weightedDeformation {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) :
    IsAlmostComplex (leftJets ht hs) (leftLp q hs) (weightedDeformation ht hA hm hτ hτG δ) := by
  have h1 := isAlmostComplex_deformation ht hs (fun i => (hA i).1.continuous)
    (coeFn_deformationOperator ht hA hm)
  have h2 : ∀ J, weightTerm ht he hτ hτG (-δ) (twistedValue (twistForm q) imaginaryForms he
      (leftJets ht hs J)) = leftLp q hs (weightTerm ht he hτ hτG (-δ)
        (twistedValue (twistForm q) imaginaryForms he J)) := fun J => by
    set f := twistedValue (twistForm q) imaginaryForms he J
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [coeFn_twistedField (hτ.memLp_top_weight he deformationSymbol (-δ))
        (hτ.isTwistedField_weight ht hτG (-δ))
        (twistedValue (twistForm q) imaginaryForms he (leftJets ht hs J)),
      coeFn_twistedField hs.isBoundedField.memLp_top (hs.isTwistedField q)
        (weightTerm ht he hτ hτG (-δ) f),
      coeFn_twistedField (hτ.memLp_top_weight he deformationSymbol (-δ))
        (hτ.isTwistedField_weight ht hτG (-δ)) f,
      SeibergWitten.coeFn_jetValue he J.1, SeibergWitten.coeFn_jetValue he (leftJets ht hs J).1,
      coeFn_twistedJetMul he ht hs.isBoundedField (hs.isTwistedField q) J] with x h3 h4 h5 h6 h7 h8
    refine h3.trans (Eq.trans ?_ h4.symm)
    have h9 : (weightTerm ht he hτ hτG (-δ) f).1 x =
      (-δ • symbolAt e deformationSymbol τ x) (J.1.1 x).1 := h5.trans (congrArg _ h6)
    have h10 : (twistedValue (twistForm q) imaginaryForms he (leftJets ht hs J)).1 x =
      formLeft (s x) (J.1.1 x).1 := h7.trans (congrArg Prod.fst h8)
    rw [h9, h10]
    simp [symbolAt, deformationSymbol_formLeft]
  have h3 : weightedDeformation ht hA hm hτ hτG δ ∘L leftJets ht hs -
      leftLp q hs ∘L weightedDeformation ht hA hm hτ hτG δ =
        deformationOperator ht hA hm ∘L leftJets ht hs -
          leftLp q hs ∘L deformationOperator ht hA hm := by
    ext1 J
    simp only [weightedDeformation, sub_apply, add_apply, ContinuousLinearMap.comp_apply, h2,
      map_add]
    abel
  rw [IsAlmostComplex, h3]
  exact h1

end FurtherProofs.PropertyP
