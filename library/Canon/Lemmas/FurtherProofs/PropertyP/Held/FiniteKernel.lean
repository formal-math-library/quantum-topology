/-
The kernel of the deformation operator has finite dimension.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.EndIndex
import Canon.Lemmas.FurtherProofs.PropertyP.Held.WeightedDeformation
import Canon.Lemmas.FurtherProofs.PropertyP.SlowNeck.WeightedSign

/-!
# The kernel of the deformation operator on a manifold with two ends

On a framed four-manifold with two product ends the operators on the slices at the limits of a
connection may have a kernel.  Then the deformation operator need not be Fredholm, but its kernel
has finite dimension: with a weight which grows slowly the operator is Fredholm.

## Main result

* `FurtherProofs.PropertyP.IsTimeUnion.finiteDimensional_ker`
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {J₁ : ModelWithCorners ℝ E₁ H₁}
  {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold J₁ ∞ N₁]
  [BoundarylessManifold J₁ N₁] [CompactSpace N₁] [T2Space N₁] [MeasurableSpace N₁] [BorelSpace N₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {J₂ : ModelWithCorners ℝ E₂ H₂}
  {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H₂ N₂] [IsManifold J₂ ∞ N₂]
  [BoundarylessManifold J₂ N₂] [CompactSpace N₂] [T2Space N₂] [MeasurableSpace N₂] [BorelSpace N₂]
  {G : Type*} [Group G] [MulAction G N₁] [MulAction G N₂] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f₁ : Fin 3 → (y : N₁) → TangentSpace J₁ y}
  {f₂ : Fin 3 → (y : N₂) → TangentSpace J₂ y}
  {τ₁ τ₂ τ : M → ℝ} {R₁ : N₁ → Matrix (Fin 4) (Fin 4) ℝ} {R₂ : N₂ → Matrix (Fin 4) (Fin 4) ℝ}
  {j₁ : OpenPartialHomeomorph (ℝ × N₁) M} {j₂ : OpenPartialHomeomorph (ℝ × N₂) M}
  {he : IsLocalFrameOn I E ∞ e univ} {β₁ : Fin 3 → N₁ → ℍ[ℝ]} {β₂ : Fin 3 → N₂ → ℍ[ℝ]}
  {K₀ : ℝ≥0} {c : ℝ}

/-- Small positive numbers are not eigenvalues of the negative of an operator on the slices. -/
private theorem exists_forall_injective {N : Type*} [TopologicalSpace N] [ChartedSpace H₁ N]
    [IsManifold J₁ ∞ N] [BoundarylessManifold J₁ N] [CompactSpace N] [T2Space N] [MeasurableSpace N]
    [BorelSpace N] [MulAction G N] {f : Fin 3 → (y : N) → TangentSpace J₁ y} (ht : IsTwist f q)
    (hf : IsLocalFrameOn J₁ E₁ ∞ f univ) {β : Fin 3 → N → ℍ[ℝ]} (hβ : IsConnection J₁ q β) :
    ∃ μ > (0 : ℝ), ∀ δ ∈ Ioc 0 μ, Function.Injective (perturbed (twistedValue (twistForm q)
      imaginaryForms hf) (sliceOperator ht hf) (connectionTerm ht hf hβ +
        δ • ContinuousLinearMap.id ℝ _)) := by
  have := completeSpace_frameSobolevJets (V := FormSpace) hf
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms hf) :=
    (isClosed_twistedJets hf imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  obtain ⟨μ, hμ, h⟩ := exists_forall_boundedFlow_eq_zero (compactResolvent_perturbed
    (compactResolvent_sliceOperator ht hf) (connectionTerm_mem_symmOps ht hf hβ))
  exact ⟨μ, hμ, fun δ hδ _ _ hab => (h δ hδ).1 ((add_assoc _ _ _).trans (hab.trans
    (add_assoc _ _ _).symm))⟩

/-- **The kernel of the deformation operator has finite dimension**, also if the operators on the
slices have a kernel. -/
theorem IsTimeUnion.finiteDimensional_ker (h : IsTimeUnion τ₁ τ₂ τ)
    (h₁ : IsProductEnd G f₁ e τ₁ R₁ j₁) (h₂ : IsProductEnd G f₂ e τ₂ R₂ j₂)
    (hf₁ : IsLocalFrameOn J₁ E₁ ∞ f₁ univ) (hf₂ : IsLocalFrameOn J₂ E₂ ∞ f₂ univ) (ht : IsTwist e q)
    (ht₁ : IsTwist f₁ q) (ht₂ : IsTwist f₂ q) (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (hc₁ : Continuous τ₁)
    (hc₂ : Continuous τ₂) (hG₁ : ∀ (g : G) (x : M), τ₁ (g • x) = τ₁ x)
    (hG₂ : ∀ (g : G) (x : M), τ₂ (g • x) = τ₂ x) (hK₀ : IsEmbedded he q K₀)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (hc : ∀ x i j k, |structureFunction he i j k x| ≤ c)
    (hβ₁ : IsConnection J₁ q β₁) (hβ₂ : IsConnection J₂ q β₂) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : IsConnection I q A) (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hl₁ : HasFormLimit τ₁ R₁ j₁ A β₁) (hl₂ : HasFormLimit τ₂ R₂ j₂ A β₂) :
    FiniteDimensional ℝ (deformationOperator ht hA hm).ker := by
  obtain ⟨μ₁, hμ₁, H₁⟩ := exists_forall_injective ht₁ hf₁ hβ₁
  obtain ⟨μ₂, hμ₂, H₂⟩ := exists_forall_injective ht₂ hf₂ hβ₂
  obtain ⟨δ, hδ, hδ₁, hδ₂⟩ : ∃ δ > 0, δ ≤ μ₁ ∧ δ ≤ μ₂ :=
    ⟨min μ₁ μ₂, lt_min hμ₁ hμ₂, min_le_left _ _, min_le_right _ _⟩
  have h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ]) := isConnection_zero I
  have hm0 : MemLp (deformationPotential he 0) ∞ (frameVolume e) :=
    memLp_top_deformationPotential (fun _ => continuous_const) hc (K := 0) fun i x => by simp
  obtain ⟨B, hB₁, hB₂, hB⟩ := h₁.exists_hasSliceLimit_pair (hf₁ := hf₁) (hf₂ := hf₂) h₂ ht ht₁ ht₂
    (h0 := h0) (hm0 := hm0) hA hm hβ₁ hβ₂ hl₁ hl₂
  have hW₁ := h₁.hasSliceLimit_weightTerm_of_eq hf₁ he ht ht₁ hτ hτG hc₁ h.left δ
  have hW₂ := h₂.hasSliceLimit_weightTerm_of_eq hf₂ he ht ht₂ hτ hτG hc₂ h.right δ
  have hF := h.isFredholm_of_hasSliceLimit (h0 := h0) (hm := hm0) h₁ h₂ hf₁ hf₂ he ht ht₁ ht₂ hτ hτG
    hc₁ hc₂ hG₁ hG₂ hc (.add h₁ hf₁ he ht ht₁ hB₁ hW₁) (.add h₂ hf₂ he ht ht₂ hB₂ hW₂)
    (H₁ δ ⟨hδ, hδ₁⟩) (H₂ δ ⟨hδ, hδ₂⟩)
  rw [ContinuousLinearMap.add_comp, ← add_assoc, ← hB] at hF
  have h1 := hF.finite_ker
  have h2 : (0 : Perturbation (I := I) e q).IsTermOver τ :=
    ⟨⟨0, fun _ _ _ _ => rfl⟩, fun _ => .inr fun _ _ _ => rfl⟩
  refine .of_injective (LinearMap.restrict (expJets ht he hτ hτG hδ.le).toLinearMap
    (q := (deformationOperator ht hA hm + weightTerm ht he hτ hτG δ ∘L
      twistedValue (twistForm q) imaginaryForms he).ker) fun J hJ => ?_) fun J J' hJ =>
        Subtype.ext (injective_expJets ht hτ hτG hδ.le (congrArg Subtype.val hJ))
  have h3 := add_weightTerm_expJets ht hK₀ hd h2 hτ hτG hδ.le hA hm J
  rwa [sliceDeriv_zero_eq_deformationOperator ht hA hm hK₀ hd hτ hτG,
    show deformationOperator ht hA hm J = 0 from hJ, map_zero] at h3

end FurtherProofs.PropertyP
