/-
The index of the deformation operator near the connection zero with small terms on a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.WeightedOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SmallTerms

/-!
# The index near the connection zero

Let `M` be a framed four-manifold with a product end, such that closed two-forms of compact support
have no pairing with themselves.  The deformation operator of the connection zero need not be
Fredholm, because its limit on the slices may have a kernel.  If a small term which is not negative
removes the kernel on the slices, then the index is that of the operator with an exponential weight,
which is onto.  So the index is not negative, and an injective operator is bijective.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.exists_forall_index_eq`: the index.
* `FurtherProofs.PropertyP.IsProductEnd.exists_forall_bijective`: injective operators.
-/

open Set MeasureTheory Manifold
open scoped Manifold ContDiff Quaternion RealInnerProductSpace ENNReal
open ContinuousLinearMap (IsFredholm adjoint)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed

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
  (h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ]))
  (hm : MemLp (deformationPotential he 0) ∞ (frameVolume e))
  (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) {C : ℝ}
  (hC : ∀ x i j k, |structureFunction he i j k x| ≤ C)
  [PreconnectedSpace (MulAction.orbitRel.Quotient G M)] [Nonempty N]
  (hc : ∀ {F : Fin 4 → Fin 4 → M → ℍ[ℝ]}, IsClosedTwoForm he F →
    (∀ i l, HasCompactSupport (F i l)) →
    ∫ x, ∑ i : Fin 3, ⟪F 0 i.succ x, F (i + 1).succ (i + 2).succ x⟫ ∂frameVolume e = 0)
include h hf ht' hC hc

/-- **The index near the connection zero** is that of the operator with a weight, which is onto. -/
theorem exists_forall_index_eq : ∃ μ > 0, ∀ δ ∈ Ioc 0 μ,
    IsFredholm (deformationOperator ht h0 hm +
      weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm q) imaginaryForms he) ∧
    Function.Surjective (deformationOperator ht h0 hm +
      weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm q) imaginaryForms he) ∧
    ∀ B K, h.HasSliceLimit hf he ht ht' B K → (∀ v, 0 ≤ ⟪K v, v⟫) → ‖K‖ ≤ μ →
      Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf)
        (sliceOperator ht' hf) K) →
      (deformationOperator ht h0 hm +
        B ∘L twistedValue (twistForm q) imaginaryForms he).toLinearMap.index =
      (deformationOperator ht h0 hm +
        weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm q) imaginaryForms he).toLinearMap.index
        := by
  have := completeSpace_frameSobolevJets (V := FormSpace) hf
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms hf) :=
    (isClosed_twistedJets hf imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  obtain ⟨μ, hμ, h1⟩ := exists_forall_boundedFlow_eq_zero (compactResolvent_sliceOperator ht' hf)
  refine ⟨μ, hμ, fun δ hδ => ?_⟩
  obtain ⟨hinj, h1⟩ := h1 δ hδ
  have hW := h.hasSliceLimit_weightTerm hf he ht ht' hτ hτG δ
  have hF := h.isFredholm_of_hasSliceLimit hf he ht ht' (h0 := h0) (hm := hm) hτ hτG hC hW hinj
  refine ⟨hF, ?_, fun B K hB hK0 hKμ hK => ?_⟩
  · have hs := ht.isTwistedSymbol_deformationSymbol
    set b₀ := twistedField (frameVolume e) _ hm (ht.isTwistedField_deformationPotential h0)
    set W := weightTerm ht he hτ hτG δ
    have h2 : deformationOperator ht h0 hm + W ∘L twistedValue (twistForm q) imaginaryForms he =
      twistedOperator ht hs he (b₀ + W) := (twistedOperator_add ht hs b₀ W).symm
    have h3 := twistedOperator_add (he := he) ht hs.adjoint
      (adjoint b₀ - twistedField (frameVolume e) _ (memLp_top_divergence hC _)
        (isTwistedField_divergence ht hs he)) (adjoint W)
    rw [sub_add_eq_add_sub, ← map_add] at h3
    rw [h2] at hF ⊢
    refine LinearMap.range_eq_top.1 ((range_twistedOperator_eq_top_iff hτ ht hs hC hF).2 ?_)
    exact (congrArg (fun D => D.ker) h3).trans
      (h.ker_weightTerm_eq_bot hf he ht hτ hτG (h0 := h0) (hm := hm) hC hc hδ.1)
  · have h2 := h.index_sub_index_eq_boundedFlow hf he ht ht' (h0 := h0) (hm := hm) hτ hτG hC hW hB
      hinj hK
    obtain ⟨B₀, hB₀, -⟩ := hB
    exact sub_eq_zero.1 (h2.trans (h1 K hB₀.symm hK0 hKμ hK))

/-- **Injective operators near the connection zero are bijective**, and so are the operators with a
weight. -/
theorem exists_forall_bijective : ∃ μ > 0, ∀ B K, h.HasSliceLimit hf he ht ht' B K →
    (∀ v, 0 ≤ ⟪K v, v⟫) → ‖K‖ ≤ μ →
    Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf)
      (sliceOperator ht' hf) K) →
    Function.Injective (deformationOperator ht h0 hm +
      B ∘L twistedValue (twistForm q) imaginaryForms he) →
    Function.Bijective (deformationOperator ht h0 hm +
      B ∘L twistedValue (twistForm q) imaginaryForms he) ∧
    ∀ δ ∈ Ioc 0 μ, Function.Bijective (deformationOperator ht h0 hm +
      weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm q) imaginaryForms he) := by
  obtain ⟨μ, hμ, h1⟩ := h.exists_forall_index_eq hf he ht ht' h0 hm hτ hτG hC hc
  refine ⟨μ, hμ, fun B K hB hK0 hKμ hK hBi => ?_⟩
  set T := deformationOperator ht h0 hm + B ∘L twistedValue (twistForm q) imaginaryForms he
  have hT := h.isFredholm_of_hasSliceLimit hf he ht ht' (h0 := h0) (hm := hm) hτ hτG hC hB hK
  have := hT.finite_coker
  have h2 : ∀ δ ∈ Ioc 0 μ, Function.Bijective (deformationOperator ht h0 hm +
      weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm q) imaginaryForms he) ∧
      T.range = ⊤ := fun δ hδ => by
    obtain ⟨h2, h3, h4⟩ := h1 δ hδ
    have := h2.finite_ker
    have h5 := h4 B K hB hK0 hKμ hK
    rw [LinearMap.index_of_injective hBi, LinearMap.index_of_surjective h3] at h5
    have h6 : Module.finrank ℝ (_ ⧸ T.range) = 0 := by omega
    exact ⟨⟨LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by omega)), h3⟩,
      Submodule.Quotient.subsingleton_iff.1 (Module.finrank_zero_iff.1 h6)⟩
  exact ⟨⟨hBi, LinearMap.range_eq_top.1 (h2 μ ⟨hμ, le_rfl⟩).2⟩, fun δ hδ => (h2 δ hδ).1⟩

end IsProductEnd

end FurtherProofs.PropertyP
