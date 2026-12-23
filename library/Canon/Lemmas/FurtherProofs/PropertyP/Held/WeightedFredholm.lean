/-
The deformation operator with a weight between flat ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndParameter.WeightedOnto
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LineExhaustion
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TranslationVolume
import Canon.Lemmas.FurtherProofs.PropertyP.Held.ProductEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Index.UnionLinearization
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Translations

/-!
# The deformation operator with a weight between two ends

On the product of the line with a closed three-manifold let a connection be exponentially close to
connections of the slices on both ends.  The deformation operator with the weight `exp (δ τ)`, where
`τ` is the time on both ends, is a Fredholm operator if `δ` is no eigenvalue of the operators of the
limits on the slices.  If moreover the self-dual curvature vanishes and the slices carry a complex
structure, then the cokernel consists of the slowly growing solutions of the adjoint equation whose
function part and component along the Kähler form are zero.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.isFredholm_weightedDeformation`: the Fredholm property.
* `FurtherProofs.PropertyP.IsProductPart.surjective_weightedDeformation`: the operator is onto if
  these solutions vanish.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Manifold MeasureTheory FarTopology.InstantonClosed
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
  [Nonempty N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f f' : Fin 3 → (y : N) → TangentSpace J y}
  {he : IsLocalFrameOn I E ∞ e univ} {hf : IsLocalFrameOn J E' ∞ f univ}
  {hf' : IsLocalFrameOn J E' ∞ f' univ} {τ σ : M → ℝ} {R R' : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j j' : OpenPartialHomeomorph (ℝ × N) M} {A A₀ : Fin 4 → M → ℍ[ℝ]} {γ γ' : Fin 3 → N → ℍ[ℝ]}
  {m δ : ℝ} (h : IsProductPart G f e univ τ R j)
  (h' : IsProductPart G f' e univ (fun x => -τ x) R' j') (ht : IsTwist e q) (ht' : IsTwist f q)
  (ht'' : IsTwist f' q) (hγ : IsConnection J q γ) (hγ' : IsConnection J q γ')
  (hγA : ∀ᶠ t in atTop, IsConstantAt R j A₀ γ t)
  (hγA' : ∀ᶠ t in atTop, IsConstantAt R' j' A₀ γ' t) (hσ : IsExhaustion e σ)
  (hσT : HasTranslations e σ) (hσt : IsTimeUnion (fun x => τ x - 1) (fun x => -τ x - 1) σ)
  (hσG : ∀ (g : G) (x : M), σ (g • x) = σ x)
include h h' ht ht' ht'' hγ hγ' hγA hγA' hσ hσT hσt hσG

namespace IsProductPart

/-- **The deformation operator with a weight is a Fredholm operator** if the weight is no eigenvalue
of the operators on the slices. -/
theorem isFredholm_weightedDeformation
    (hgap : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf)
      (sliceOperator ht' hf) (connectionTerm ht' hf hγ + -δ • ContinuousLinearMap.id ℝ _)))
    (hgap' : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf')
      (sliceOperator ht'' hf') (connectionTerm ht'' hf' hγ' + -δ • ContinuousLinearMap.id ℝ _)))
    (hA : IsConnection I q A) (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hm0 : 0 < m) (hAm : ∃ K : ℝ, ∀ x, ‖toForm (A - A₀) x‖ ≤ K * Real.exp (-(m * |τ x|))) :
    IsFredholm (weightedDeformation ht hA hm hσ hσG δ) := by
  have hτ := h.contMDiff_time.continuous
  obtain ⟨c, hc⟩ := hσT.exists_structureFunction_le he (hσ.isCompact_le 1)
  obtain ⟨j₁, h₁, hj₁⟩ := h.exists_isProductEnd 1
  obtain ⟨j₂, h₂, hj₂⟩ := h'.exists_isProductEnd 1
  have hc₁ : Continuous fun x => τ x - 1 := hτ.sub continuous_const
  have hc₂ : Continuous fun x => -τ x - 1 := hτ.neg.sub continuous_const
  obtain ⟨K, hK⟩ := hAm
  have h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ]) := isConnection_zero I
  have hm0' : MemLp (deformationPotential he 0) ∞ (frameVolume e) :=
    memLp_top_deformationPotential (fun _ => continuous_const) hc (K := 0) fun i x => by simp
  obtain ⟨B, hB₁, hB₂, hB⟩ := h₁.exists_hasSliceLimit_pair (hf₁ := hf) (hf₂ := hf') h₂ ht ht' ht''
    (h0 := h0) (hm0 := hm0') hA hm hγ hγ' (h.hasFormLimit h₁ hj₁ hγA hm0 hK)
    (h'.hasFormLimit h₂ hj₂ hγA' hm0 fun z => by rw [abs_neg]; exact hK z)
  have hW₁ := h₁.hasSliceLimit_weightTerm_of_eq hf he ht ht' hσ hσG hc₁ hσt.left (-δ)
  have hW₂ := h₂.hasSliceLimit_weightTerm_of_eq hf' he ht ht'' hσ hσG hc₂ hσt.right (-δ)
  have hW : weightedDeformation ht hA hm hσ hσG δ = deformationOperator ht h0 hm0' +
      (B + weightTerm ht he hσ hσG (-δ)) ∘L twistedValue (twistForm q) imaginaryForms he := by
    rw [ContinuousLinearMap.add_comp, ← add_assoc, ← hB, weightedDeformation]
  rw [hW]
  exact hσt.isFredholm_of_hasSliceLimit h₁ h₂ hf hf' he ht ht' ht'' hσ hσG hc₁ hc₂
    (fun g x => by rw [h.time_smul_line]) (fun g x => by rw [h.time_smul_line]) hc
    (IsProductEnd.HasSliceLimit.add h₁ hf he ht ht' hB₁ hW₁)
    (IsProductEnd.HasSliceLimit.add h₂ hf' he ht ht'' hB₂ hW₂) hgap hgap'

/-- **The deformation operator with a weight is onto** if the slowly growing solutions of the
adjoint equation vanish whose function part and component along the Kähler form are zero. -/
theorem surjective_weightedDeformation (hδ : 0 < δ)
    (hgap : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf)
      (sliceOperator ht' hf) (connectionTerm ht' hf hγ + -δ • ContinuousLinearMap.id ℝ _)))
    (hgap' : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf')
      (sliceOperator ht'' hf') (connectionTerm ht'' hf' hγ' + -δ • ContinuousLinearMap.id ℝ _)))
    (hA : IsConnection I q A) (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hF : ∀ i x, selfDualCurvature he A i x = 0) (hm0 : 0 < m)
    (hAm : ∃ K : ℝ, ∀ x, ‖toForm (A - A₀) x‖ ≤ K * Real.exp (-(m * |τ x|)))
    {C₀ B : ℝ≥0} (hC₀ : HasGap (I := I) e q A C₀) (hB : ∀ x i, |frameDeriv e i σ x| ≤ B)
    (hδC : C₀ * (4 * B * δ) < 1) {s : M → ℍ[ℝ]} (hs : IsComplexField he G s)
    (h0 : ∀ x, leftCommutator he s x = 0)
    (hco : ∀ w : M → FormSpace, ContMDiff I 𝓘(ℝ, FormSpace) ∞ w →
      IsCarried (twistForm q) imaginaryForms w → (∀ x, deformationAdjointAt he A w x = 0) →
      (∀ x, w x 0 = 0) → (∀ x, formLeft (s x) (w x) 0 = 0) →
      ∀ C, (∀ x, ‖w x‖ ≤ C * Real.exp (δ * σ x)) → w = 0) :
    Function.Surjective (weightedDeformation ht hA hm hσ hσG δ) := by
  have hE : Module.finrank ℝ E = 4 :=
    (Module.finrank_eq_card_basis (he.toBasisAt (mem_univ (j (0, Classical.arbitrary N))))).trans
      (Fintype.card_fin 4)
  obtain ⟨c, hc⟩ := hσT.exists_structureFunction_le he (hσ.isCompact_le 1)
  obtain ⟨S, hS⟩ := hσT.exists_isSobolevPiece_univ he hE hσ
  obtain ⟨χ, hχ⟩ := hσT.exists_isSlowCutoff he hσ hσG
  refine surjective_weightedDeformation_of_forall_eq_zero ht hA hm hσ hσG hc hσT
    (hσ.eLpNorm_four_le hS) (h.isFredholm_weightedDeformation h' ht ht' ht'' hγ hγ' hγA hγA' hσ hσT
      hσt hσG hgap hgap' hA hm hm0 hAm) fun w hw hwc hD ⟨C, hC⟩ => ?_
  lift δ to ℝ≥0 using hδ.le
  have hC' : ∀ x, ‖w x‖ ≤ C.toNNReal * Real.exp (δ * σ x) := fun x =>
    (hC x).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (Real.exp_pos _).le)
  exact hco w hw hwc hD (hC₀.apply_zero_eq_zero hχ hσ hσG hB (by exact_mod_cast hδC) hA hF hw hwc hD
    fun x => (PiLp.norm_apply_le (w x) 0).trans (hC' x)) (hC₀.formLeft_apply_zero_eq_zero hχ hσ hσG
      hB (by exact_mod_cast hδC) hA hF hw hwc hD hs.contMDiff hs.mul_self hs.smul h0 hC') C hC

end IsProductPart

end FurtherProofs.PropertyP
