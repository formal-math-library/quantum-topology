/-
Lower bounds on product ends for operators on the slices which vary slowly.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ProductFredholm
import Canon.Lemmas.FurtherProofs.PropertyP.SlowNeck.Slabs

/-!
# Slowly varying operators on the slices

On a framed four-manifold with a product end consider the deformation operator of the zero
connection plus a bounded operator of order zero.  On each long slab of the end let it be close to
an operator on the slices, and let the operators on the slices be bounded below with one constant.
Then the operator and its formal adjoint are bounded below far out.

## Main definitions

* `FurtherProofs.PropertyP.IsProductEnd.IsSlow`: operators which are close to operators on the
  slices on each slab.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.exists_forall_norm_le_of_isSlow`: the lower bounds.
* `FurtherProofs.PropertyP.IsProductEnd.exists_forall_equiv_of_isSlow`: the inverses.
-/

open scoped Manifold ContDiff ENNReal Matrix Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory
open ContinuousLinearMap (adjoint)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow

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
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

namespace IsProductEnd

variable (h : IsProductEnd G f e τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
  (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f q)

/-- From the time `T` on the operator `B` commutes with functions of the time, and on each slab of
half width `l` it is closer than `m` to an operator on the slices for which the operator on the
slices is bounded below by `δ`. -/
structure IsSlow (δ m l T : ℝ) (B : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) : Prop where
  isLayeredAbove : IsLayeredAbove T τ B
  exists_isSliceOperator (t : ℝ) (hT : T + l ≤ t) : ∃ K B₀,
    IsSliceOperator (h.formProduct hf he ht ht') (h.valueProduct hf he ht ht') K B₀ ∧
      (∀ a, δ * ‖twistedValue (twistForm q) imaginaryForms hf a‖ ≤
        ‖perturbed (twistedValue (twistForm q) imaginaryForms hf) (sliceOperator ht' hf) K a‖) ∧
      ∀ u : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e),
        (∀ᵐ x ∂frameVolume e, l < |τ x - t| → u.1 x = 0) → ‖(B - B₀) u‖ ≤ m * ‖u‖

/-- **Slowly varying operators on the slices** give operators which are bounded below far out. -/
theorem exists_forall_norm_le_of_isSlow (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ]))
    (hm : MemLp (deformationPotential he 0) ∞ (frameVolume e)) {C : ℝ}
    (hC : ∀ x i j k, |structureFunction he i j k x| ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m > 0, ∃ l > 0, ∃ C' : ℝ, ∀ T, 1 ≤ T → ∀ B, h.IsSlow hf he ht ht' δ m l T B →
      (∀ A, A.1 ∈ supportedJets FormSpace he {x | T + 2 * l ≤ τ x} →
        ‖twistedValue (twistForm q) imaginaryForms he A‖ ≤ C' * ‖(deformationOperator ht h0 hm +
          B ∘L twistedValue (twistForm q) imaginaryForms he) A‖) ∧
      ∀ A, A.1 ∈ supportedJets FormSpace he {x | T + 2 * l ≤ τ x} →
        ‖twistedValue (twistForm q) imaginaryForms he A‖ ≤ C' * ‖(deformationAdjoint ht h0 hC hm +
          adjoint B ∘L twistedValue (twistForm q) imaginaryForms he) A‖ := by
  have hr := ht.isIsometricAction_twistForm
  have := completeSpace_frameSobolevJets (V := FormSpace) hf
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms hf) :=
    (isClosed_twistedJets hf imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have hs := ht.isTwistedSymbol_deformationSymbol
  have hS := (h.isTurnField he ht ht').1
  have hS' := (h.isTurnField_value he ht ht').1
  obtain ⟨C₁, hC₁0, hC₁⟩ := h.exists_forall_norm_twistedValue_le hf he hS hS' ht ht' hr
    (twistedValue (twistForm q) imaginaryForms hf) hδ
  obtain ⟨C₂, hC₂0, hC₂⟩ := h.exists_forall_norm_twistedValue_le hf he hS' hS ht ht' hr
    (twistedValue (twistForm q) imaginaryForms hf) hδ
  obtain ⟨l₁, hl₁0, hl₁⟩ := exists_forall_norm_le_of_near hτ hτG ht hs he (add_nonneg hC₁0 hC₂0)
  obtain ⟨l₂, hl₂0, hl₂⟩ := exists_forall_norm_le_of_near hτ hτG ht hs.adjoint he
    (add_nonneg hC₁0 hC₂0)
  obtain ⟨hD, hD'⟩ := h.isEndOperator_deformationOperator hf he ht ht' (h0 := h0) (hm := hm) hτ hC
  have hl0 : 0 < max l₁ l₂ := hl₁0.trans_le (le_max_left _ _)
  refine ⟨(2 * (C₁ + C₂) + 1)⁻¹, by positivity, max l₁ l₂ + 1, by positivity, 4 * (C₁ + C₂),
    fun T hT B hB => ?_⟩
  have hsub : {x | T + 2 * (max l₁ l₂ + 1) ≤ τ x} ⊆ {x | T + 1 + 2 * max l₁ l₂ ≤ τ x} :=
    fun x hx => by
      have h1 : T + 2 * (max l₁ l₂ + 1) ≤ τ x := hx
      show T + 1 + 2 * max l₁ l₂ ≤ τ x
      linarith
  have hsub' : {x | T + 1 ≤ τ x} ⊆ {x | 2 ≤ τ x} := fun x hx => by
    have h1 : T + 1 ≤ τ x := hx
    show 2 ≤ τ x
    linarith
  have hsmall : ∀ {a b : ℝ}, 0 ≤ b → a ≤ (2 * (C₁ + C₂) + 1)⁻¹ * b → 2 * (C₁ + C₂) * a ≤ b :=
    fun {a b} hb hab => by
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hab
      rcases le_or_gt 0 a with ha | ha
      · linarith
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) ha.le).trans hb
  let b₀ := twistedField (frameVolume e) _ hm (ht.isTwistedField_deformationPotential h0)
  have hlay : IsLayeredAbove (T + 1) τ (b₀ + B) :=
    (isLayeredAbove_twistedField hm _ _ τ).add (hB.isLayeredAbove.mono (by linarith))
  constructor
  · intro A hA
    have h1 := hl₁ _ (le_max_left l₁ l₂) (T + 1) (b₀ + B) hlay (fun t ht0 => ?_) A
      (supportedJets_mono hsub hA)
    · rw [twistedOperator_add ht hs] at h1
      exact h1
    · obtain ⟨K, B₀, hB₀, hK, hnear⟩ := hB.exists_isSliceOperator t (by linarith)
      refine ⟨b₀ + B₀, fun A hA => ?_, fun u hu => ?_⟩
      · have h2 := hC₁ _ (compactResolvent_perturbed (compactResolvent_sliceOperator ht' hf)
          hB₀.symm) hK _ (hD.add_sliceOperator hB₀) A (supportedJets_mono hsub' hA)
        rw [twistedOperator_add ht hs]
        exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      · rw [add_sub_add_left_eq_sub]
        exact hsmall (norm_nonneg _) (hnear u (hu.mono fun x hx hx' => hx (by linarith)))
  · intro A hA
    let d := twistedField (frameVolume e) _ (memLp_top_divergence hC _)
      (isTwistedField_divergence ht hs he)
    have h1 := hl₂ _ (le_max_right l₁ l₂) (T + 1) (adjoint (b₀ + B) - d)
      ((hlay.adjoint hτG).sub (isLayeredAbove_twistedField _ _ _ τ)) (fun t ht0 => ?_) A
      (supportedJets_mono hsub hA)
    · have h2 := twistedAdjoint_add ht hs hC b₀ B
      exact h1.trans_eq (congrArg (fun D => _ * ‖D A‖) h2)
    · obtain ⟨K, B₀, hB₀, hK, hnear⟩ := hB.exists_isSliceOperator t (by linarith)
      refine ⟨adjoint (b₀ + B₀) - d, fun A hA => ?_, fun u hu => ?_⟩
      · have h2 := hC₂ _ (compactResolvent_neg (compactResolvent_perturbed
          (compactResolvent_sliceOperator ht' hf) hB₀.symm))
            (fun a => (hK a).trans_eq (norm_neg _).symm) _ (hD'.neg_add_sliceOperator (hB₀.adjoint
              (h.isProductMap_twistedProduct hf he _) (h.isProductMap_twistedProduct hf he _))) A
          (supportedJets_mono hsub' hA)
        rw [_root_.neg_apply, norm_neg] at h2
        have h3 := twistedAdjoint_add ht hs hC b₀ B₀
        refine (h2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁0)
          (norm_nonneg _))).trans_eq ?_
        exact (congrArg (fun D => _ * ‖D A‖) h3).symm
      · have h3 := (hB.isLayeredAbove.sub
          (h.isLayeredAbove_sliceOperator hf he _ _ hτG hB₀ T)).norm_adjoint_le hτG hτ
          (by positivity) (by linarith) (by linarith) hnear (g := u) (hu.mono fun x hx hx' =>
            hx (by linarith))
        refine hsmall (norm_nonneg _) (h3.trans_eq' ?_)
        rw [sub_sub_sub_cancel_right, ← map_sub, add_sub_add_left_eq_sub]

variable {F U : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

/-- **Slowly varying operators on the slices far out.**  If the operator with finitely many
conditions is invertible, then it stays invertible, with one bound, when its part of order zero is
changed far out to one which varies slowly. -/
theorem exists_forall_equiv_of_isSlow (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ]))
    (hm : MemLp (deformationPotential he 0) ∞ (frameVolume e)) {C : ℝ}
    (hC : ∀ x i j k, |structureFunction he i j k x| ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m > 0, ∃ l > 0, ∀ (T : ℝ) (B₀ : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e))
      (Λ : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] F) (c : U →L[ℝ] F)
      (S₀ : (TwistedJets (twistForm q) imaginaryForms he × U) ≃L[ℝ]
        (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) × F)) (b : ℝ),
      1 ≤ T → IsLayeredAbove T τ B₀ →
      (∀ A, A.1 ∈ supportedJets FormSpace he {x | T + 2 * l ≤ τ x} → Λ A = 0) →
      S₀.toContinuousLinearMap = border (deformationOperator ht h0 hm +
        B₀ ∘L twistedValue (twistForm q) imaginaryForms he) Λ c →
      ∃ L₀ C' : ℝ, ∀ L, L₀ ≤ L → ∀ B, h.IsSlow hf he ht ht' δ m l T B → ‖B‖ ≤ b →
        (∀ u, (∀ᵐ x ∂frameVolume e, L < τ x → u.1 x = 0) → B u = B₀ u) →
        ∃ S : (TwistedJets (twistForm q) imaginaryForms he × U) ≃L[ℝ]
            (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) × F),
          S.toContinuousLinearMap = border (deformationOperator ht h0 hm +
            B ∘L twistedValue (twistForm q) imaginaryForms he) Λ c ∧
          ∀ z, ‖S.symm z‖ ≤ C' * ‖z‖ := by
  have hs := ht.isTwistedSymbol_deformationSymbol
  obtain ⟨m, hm0, l, hl0, C', hbound⟩ := h.exists_forall_norm_le_of_isSlow hf he ht ht' hτ hτG h0 hm
    hC hδ
  refine ⟨m, hm0, l, hl0, fun T B₀ Λ c S₀ b hT hB₀ hΛ hS₀ => ?_⟩
  let b₀ := twistedField (frameVolume e) _ hm (ht.isTwistedField_deformationPotential h0)
  have hlay : IsLayeredAbove (T + 2 * l) τ (b₀ + B₀) :=
    (isLayeredAbove_twistedField hm _ _ τ).add (hB₀.mono (by linarith))
  have hadd := twistedOperator_add (he := he) ht hs b₀
  obtain ⟨L₀, C₁, h1⟩ := exists_forall_equiv_border hτ hτG ht hs hC hlay hΛ
    (hS₀.trans (congrArg (border · Λ c) (hadd B₀).symm)) (‖b₀‖ + b) C'
  refine ⟨L₀, C₁, fun L hL B hB hBb hBB => ?_⟩
  obtain ⟨S, hS, hS'⟩ := h1 L hL (b₀ + B)
    ((isLayeredAbove_twistedField hm _ _ τ).add (hB.isLayeredAbove.mono (by linarith)))
    ((norm_add_le _ _).trans (by linarith)) (fun u hu => congrArg (b₀ u + ·) (hBB u hu))
    (fun A hA => ((hbound T hT B hB).1 A hA).trans_eq (congrArg (fun D => _ * ‖D A‖) (hadd B).symm))
    fun A hA => ((hbound T hT B hB).2 A hA).trans_eq
      (congrArg (fun D => _ * ‖D A‖) (twistedAdjoint_add ht hs hC b₀ B).symm)
  exact ⟨S, hS.trans (congrArg (border · Λ c) (hadd B)), hS'⟩

end IsProductEnd

end FurtherProofs.PropertyP
