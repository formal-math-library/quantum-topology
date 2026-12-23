/-
The index of the linearised equation, the charge, and the level of the limit.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.UnionEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ExpLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceLevel
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TrivialDegree
import Canon.Lemmas.FurtherProofs.PropertyP.Index.UnionLinearization

/-!
# The index, the charge and the level

On a framed four-manifold with a product end let the perturbation be a term of the connections on
the slices, and let a connection of finite energy tend to a flat connection `β` on the slices.  Then
the index of the linearised equation is twice the charge and the level of `β`, up to a number which
depends only on the manifold.  The manifold may have further ends, on which the limit is trivial as
a connection of rotations.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.index_eq_level`: one end.
* `FurtherProofs.PropertyP.IsTimeUnion.index_eq_level`: two ends.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame chernSimons starCurvature)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {N₁ : Type} [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₁]
  [IsManifold (𝓡 3) ∞ N₁] [CompactSpace N₁] [MeasurableSpace N₁] [BorelSpace N₁] [T2Space N₁]
  {G : Type*} [CommGroup G] [MulAction G N₁] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {o₁ : Manifold.Orientation (𝓡 3) N₁} {f₁ : OrientedFrame o₁}
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ₁ τ₂ τ : M → ℝ}
  {R₁ : N₁ → Matrix (Fin 4) (Fin 4) ℝ} {j₁ : OpenPartialHomeomorph (ℝ × N₁) M}
  {he : IsLocalFrameOn I E ∞ e univ} {P : Perturbation (I := I) e q} {S : SliceTerm f₁.isFrame q}
  {ρ : ℝ → ℝ} {A : Fin 4 → M → ℍ[ℝ]} {β : Fin 3 → N₁ → ℍ[ℝ]} {C : ℝ≥0} {L : ℝ}
  {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
  {K : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f₁.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f₁.toFun))}
  {B : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
  {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}
  {hm0 : MemLp (deformationPotential he 0) ∞ (frameVolume e)}
  (ht : IsTwist e q) (ht₁ : IsTwist f₁.toFun q) (hτ : IsExhaustion e τ)
  (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
  (hL : ∀ x i j k, |structureFunction he i j k x| ≤ L) (hρ : ∃ T, ∀ t, T < t → ρ t = 1)
  (hA : IsConnection I q A) (hE : Integrable (energyDensity he A) (frameVolume e))
  (hβ : IsConnection (𝓡 3) q β) (hβ0 : starCurvature f₁ β = 0) (hker : S.HasNoKernel ht₁ hβ)
  (hD : IsLinearization he P A D)
  (hK : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f₁.isFrame)
    (sliceOperator ht₁ f₁.isFrame) K))
include hτ hτG hC hd hL hρ hA hE hβ0 hker hD hK

/-- **The index and the level** with one end. -/
theorem IsProductEnd.index_eq_level (h : IsProductEnd G f₁.toFun e τ R₁ j₁)
    (hP : P.IsEndTerm S τ R₁ j₁ ρ) (hlim : HasExpLimit τ R₁ j₁ A β)
    (hB : h.HasSliceLimit f₁.isFrame he ht ht₁ B K) :
    IsFredholm D ∧ (D.toLinearMap.index : ℝ) = (deformationOperator ht h0 hm0 +
      B ∘L twistedValue (twistForm q) imaginaryForms he).toLinearMap.index + 2 * charge he A +
        S.level ht₁ K hβ := by
  obtain ⟨B', hB', rfl⟩ := h.exists_hasSliceLimit_of_isLinearization ht ht₁ hτ hτG hC hd hL
    (h0 := h0) (hm0 := hm0) hP hρ hA hβ hlim.hasFormLimit hD
  refine ⟨h.isFredholm_of_hasSliceLimit f₁.isFrame he ht ht₁ hτ hτG hL hB' hker, ?_⟩
  have h1 := h.index_sub_index_eq_boundedFlow f₁.isFrame he ht ht₁ hτ hτG hL hB hB' hK hker
    (h0 := h0) (hm := hm0)
  have h2 := h.charge_eq f₁.isFrame he hτ (fun i => (hA i).1) (fun i => (hA i).2.1) hE
    (fun i => (hβ i).1.continuous) (fun i => (hβ i).2.1)
    (hlim.memLp h f₁.isFrame he hτ.contMDiff.continuous (fun i => (hA i).1.continuous)
      (fun i => (hβ i).1.continuous) (by simp))
    (hlim.memLp h f₁.isFrame he hτ.contMDiff.continuous (fun i => (hA i).1.continuous)
      (fun i => (hβ i).1.continuous) (by simp))
  rw [← chernSimons_eq_of_starCurvature_eq_zero (fun i => (hβ i).2.1) hβ0] at h2
  have h3 := congrArg (Int.cast (R := ℝ)) h1
  rw [h2, SliceTerm.level, ← h3]
  push_cast
  ring

variable {N₂ : Type} [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₂]
  [IsManifold (𝓡 3) ∞ N₂] [CompactSpace N₂] [MeasurableSpace N₂] [BorelSpace N₂] [T2Space N₂]
  [MulAction G N₂] {o₂ : Manifold.Orientation (𝓡 3) N₂} {f₂ : OrientedFrame o₂}
  {R₂ : N₂ → Matrix (Fin 4) (Fin 4) ℝ} {j₂ : OpenPartialHomeomorph (ℝ × N₂) M}
  {γ : Fin 3 → N₂ → ℍ[ℝ]} {T : N₂ → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {r : ℝ}

/-- **The index and the level** with two ends.  On the second end the operator on the slices has no
kernel, and the limit `γ` has a trivialisation. -/
theorem IsTimeUnion.index_eq_level [IsKleinFour G] (h : IsTimeUnion τ₁ τ₂ τ)
    (h₁ : IsProductEnd G f₁.toFun e τ₁ R₁ j₁) (h₂ : IsProductEnd G f₂.toFun e τ₂ R₂ j₂)
    (ht₂ : IsTwist f₂.toFun q) (hc₁ : Continuous τ₁) (hc₂ : Continuous τ₂)
    (hG₁ : ∀ (g : G) (x : M), τ₁ (g • x) = τ₁ x) (hG₂ : ∀ (g : G) (x : M), τ₂ (g • x) = τ₂ x)
    (hP : P.IsEndTerm S τ₁ R₁ j₁ ρ) (hP' : P.HasDomain {x | τ₂ x ≤ r})
    (hlim₁ : HasExpLimit τ₁ R₁ j₁ A β) (hlim₂ : HasExpLimit τ₂ R₂ j₂ A γ)
    (hγ : IsConnection (𝓡 3) q γ) (hT : IsTrivialisation (𝓡 3) f₂.toFun q γ univ T)
    (hinj : Function.Injective (sliceOperator ht₂ f₂.isFrame))
    (hB₁ : h₁.HasSliceLimit f₁.isFrame he ht ht₁ B K) (hB₂ : IsSmallFarOut τ₂ B) :
    IsFredholm D ∧ (D.toLinearMap.index : ℝ) = (deformationOperator ht h0 hm0 +
      B ∘L twistedValue (twistForm q) imaginaryForms he).toLinearMap.index + 2 * charge he A +
        S.level ht₁ K hβ := by
  have hc : IsConnection (𝓡 3) q (0 : Fin 3 → N₂ → ℍ[ℝ]) := isConnection_zero _
  have hinj0 : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f₂.isFrame)
      (sliceOperator ht₂ f₂.isFrame) (connectionTerm ht₂ f₂.isFrame hc)) := by
    rwa [perturbed_connectionTerm_zero]
  obtain ⟨U, -, hi⟩ := hT.exists_intertwines ht₂ hγ
  have hinj1 := injective_perturbed_of_intertwines hi
    (compactResolvent_sliceOperator ht₂ f₂.isFrame).injective hinj
  have hB₂' : h₂.HasSliceLimit f₂.isFrame he ht ht₂ B (connectionTerm ht₂ f₂.isFrame hc) :=
    ⟨0, ⟨connectionTerm_mem_symmOps ht₂ f₂.isFrame hc, fun v f u => by
      rw [connectionTerm_zero]; simp, fun z u _ => by simp⟩, by rwa [sub_zero]⟩
  obtain ⟨B', hB₁', hB₂'', rfl⟩ := h.exists_hasSliceLimit_of_isLinearization h₁ h₂ ht ht₁ ht₂ hτ hc₁
    hc₂ hG₁ hG₂ hC hd hL (h0 := h0) (hm0 := hm0) hP hρ hP' hA hβ hγ hlim₁.hasFormLimit
    hlim₂.hasFormLimit hD (hf₂ := f₂.isFrame)
  refine ⟨h.isFredholm_of_hasSliceLimit h₁ h₂ f₁.isFrame f₂.isFrame he ht ht₁ ht₂ hτ hτG hc₁ hc₂ hG₁
    hG₂ hL hB₁' hB₂'' hker hinj1, ?_⟩
  have h3 := h.index_sub_index_eq_boundedFlow_add h₁ h₂ f₁.isFrame f₂.isFrame he ht ht₁ ht₂ hτ hτG
    hc₁ hc₂ hG₁ hG₂ hL hB₁ hB₂' hK hinj0 hB₁' hB₂'' hker hinj1 (h0 := h0) (hm := hm0)
  obtain ⟨a, b, p, p', hp⟩ := ht₂.exists_isOddPair
  have h4 := hT.boundedFlow_eq ht₂ hγ hp
  have h5 := h.charge_eq h₁ h₂ f₁.isFrame f₂.isFrame he hτ hc₁ hc₂ (fun i => (hA i).1)
    (fun i => (hA i).2.1) hE (fun i => (hβ i).1.continuous) (fun i => (hγ i).1.continuous)
    (fun i => (hβ i).2.1) (fun i => (hγ i).2.1)
    (fun p hp => hlim₁.memLp h₁ f₁.isFrame he hc₁ (fun i => (hA i).1.continuous)
      (fun i => (hβ i).1.continuous) hp)
    fun p hp => hlim₂.memLp h₂ f₂.isFrame he hc₂ (fun i => (hA i).1.continuous)
      (fun i => (hγ i).1.continuous) hp
  rw [mul_add, ← chernSimons_eq_of_starCurvature_eq_zero (fun i => (hβ i).2.1) hβ0] at h5
  have h6 := congrArg (Int.cast (R := ℝ)) h3
  rw [Int.cast_sub, Int.cast_add, h4] at h6
  rw [h5, SliceTerm.level]
  linarith

end FurtherProofs.PropertyP
