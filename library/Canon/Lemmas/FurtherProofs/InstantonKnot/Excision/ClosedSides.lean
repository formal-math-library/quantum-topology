/-
The index of operators over manifolds which consist of the same parts, two of which are closed.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.CutDirac
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.Index

/-!
# Cutting and pasting with two closed manifolds

Four manifolds with bundles consist of the same parts, and two of them are closed.  Let operators of
Dirac type over the other two have terms of order zero which need not be local, but agree far out.
Then the sum of the indices does not change.

## Main result

* `FurtherProofs.InstantonKnot.IsBundlePasting.index_add_index_of_compactSpace`
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold
open FurtherProofs.PropertyP (neckLeft neckLeft_eq_zero)
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  [IsManifold I₁ ∞ N₁] [MeasurableSpace N₁] [BorelSpace N₁] [BoundarylessManifold I₁ N₁]
  [SigmaCompactSpace N₁] [T2Space N₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H₂ N₂]
  [IsManifold I₂ ∞ N₂] [MeasurableSpace N₂] [BorelSpace N₂] [BoundarylessManifold I₂ N₂]
  [CompactSpace N₂] [T2Space N₂]
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
  [MeasurableSpace E₃] [BorelSpace E₃] {H₃ : Type*} [TopologicalSpace H₃]
  {I₃ : ModelWithCorners ℝ E₃ H₃} {N₃ : Type*} [TopologicalSpace N₃] [ChartedSpace H₃ N₃]
  [IsManifold I₃ ∞ N₃] [MeasurableSpace N₃] [BorelSpace N₃] [BoundarylessManifold I₃ N₃]
  [SigmaCompactSpace N₃] [T2Space N₃]
  {E₄ : Type*} [NormedAddCommGroup E₄] [NormedSpace ℝ E₄] [FiniteDimensional ℝ E₄]
  [MeasurableSpace E₄] [BorelSpace E₄] {H₄ : Type*} [TopologicalSpace H₄]
  {I₄ : ModelWithCorners ℝ E₄ H₄} {N₄ : Type*} [TopologicalSpace N₄] [ChartedSpace H₄ N₄]
  [IsManifold I₄ ∞ N₄] [MeasurableSpace N₄] [BorelSpace N₄] [BoundarylessManifold I₄ N₄]
  [CompactSpace N₄] [T2Space N₄]
  {n : ℕ} {T₁ : MetricFrame I₁ N₁ n} {T₂ : MetricFrame I₂ N₂ n} {T₃ : MetricFrame I₃ N₃ n}
  {T₄ : MetricFrame I₄ N₄ n} {h₁ : N₁ → ℝ} {h₂ : N₂ → ℝ} {h₃ : N₃ → ℝ} {h₄ : N₄ → ℝ}
  {lower₁₃ : OpenPartialHomeomorph N₁ N₃} {lower₂₄ : OpenPartialHomeomorph N₂ N₄}
  {upper₁₄ : OpenPartialHomeomorph N₁ N₄} {upper₂₃ : OpenPartialHomeomorph N₂ N₃}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F₁ : MetricBundle T₁ V} {F₂ : MetricBundle T₂ V} {F₃ : MetricBundle T₃ V}
  {F₄ : MetricBundle T₄ V} {γ : Fin n → V →L[ℝ] W}
  {C₁ : Lp V 2 T₁.volume →L[ℝ] Lp W 2 T₁.volume} {C₃ : Lp V 2 T₃.volume →L[ℝ] Lp W 2 T₃.volume}

/-- **Cutting and pasting of indices** if two of the four manifolds are closed. -/
theorem IsBundlePasting.index_add_index_of_compactSpace
    (P : IsBundlePasting F₁ F₂ F₃ F₄ h₁ h₂ h₃ h₄ lower₁₃ lower₂₄ upper₁₄ upper₂₃)
    (hC₁ : ∀ K, IsCompact K → ∃ Q, IsCompact Q ∧ ∀ (J : F₁.jets) (w : N₁ → V), F₁.IsJet J.1 w →
      (∀ x ∈ Q, w x = 0) → ∀ᵐ x ∂T₁.volume, x ∈ K → C₁ (F₁.jetValue J) x = 0)
    (hC₃ : ∀ ⦃δ⦄ (s : T₃.IsSharedCutoff T₁ lower₁₃.symm δ (neckLeft ∘ h₃) (neckLeft ∘ h₁)),
      ∃ Q, IsCompact Q ∧ ∀ (J : F₁.jets) (w : N₁ → V), F₁.IsJet J.1 w → (∀ x ∈ Q, w x = 0) →
        C₃ (s.cutLp V (F₁.jetValue J)) = s.cutLp W (C₁ (F₁.jetValue J)))
    (hf₁ : IsFredholm (F₁.diracOperator γ C₁)) (hf₂ : IsFredholm (F₂.diracOperator γ 0))
    (hf₃ : IsFredholm (F₃.diracOperator γ C₃)) (hf₄ : IsFredholm (F₄.diracOperator γ 0)) :
    (F₁.diracOperator γ C₁).toLinearMap.index + (F₂.diracOperator γ 0).toLinearMap.index =
      (F₃.diracOperator γ C₃).toLinearMap.index + (F₄.diracOperator γ 0).toLinearMap.index := by
  refine P.index_add_index (σ := symbolMap γ) rfl rfl rfl rfl (fun δ s => ?_) ?_ (fun δ s => ?_)
    (fun δ s => ?_) hf₁ hf₂ hf₃ hf₄
  · obtain ⟨Q, hQ, h⟩ := hC₃ s
    refine (congrArg IsCompactOperator (funext fun J => ?_)).mp
      (F₁.isCompactOperator_of_forall_eq_zero (C := C₃ ∘L s.cutLp V - s.cutLp W ∘L C₁) hQ
        fun J w hJ hw => sub_eq_zero.2 (h J w hJ hw))
    exact congrArg (fun f => C₃ f - s.cutLp W (C₁ (F₁.jetValue J)))
      (s.jetValue_cutJets P.isIdentification₁₃.symm J).symm
  · exact commuteCut_of_isCompactOperator isCompactOperator_zero isCompactOperator_zero
  · have hlt {t : ℝ} (ht : t ≤ 1 / 2) : t < 1 := ht.trans_lt (by norm_num)
    have hK : IsCompact {x | -h₁ x ≤ 1 / 2} := by
      have h1 : IsCompact {y | -h₄ y ≤ 1 / 2} :=
        (isClosed_le P.contMDiff₄.continuous.neg continuous_const).isCompact
      refine (h1.image_of_continuousOn (upper₁₄.continuousOn_symm.mono fun y hy =>
        P.isLowerPart₁₄.target_eq.ge (hlt hy))).of_isClosed_subset (isClosed_le
          P.contMDiff₁.continuous.neg continuous_const) fun x hx => ⟨upper₁₄ x,
            (P.isLowerPart₁₄.apply_eq x (hlt hx)).trans_le hx,
              upper₁₄.left_inv (P.isLowerPart₁₄.source_eq.ge (hlt hx))⟩
    obtain ⟨Q, hQ, h⟩ := hC₁ _ hK
    refine (congrArg IsCompactOperator (funext fun J => ?_)).mp
      (F₁.isCompactOperator_of_forall_eq_zero (C := -(s.cutLp W ∘L C₁)) hQ fun J w hJ hw => ?_)
    · exact (zero_sub _).symm
    · refine neg_eq_zero.2 (Lp.ext ?_)
      filter_upwards [s.coeFn_cutLp (C₁ (F₁.jetValue J)),
        s.toIsIdentification.ae_comp (h J w hJ hw), Lp.coeFn_zero W 2 T₄.volume] with y h1 h2 h3
      refine h1.trans (Eq.trans ?_ h3.symm)
      rcases le_total (1 / 2) (-h₄ y) with hy | hy
      · exact (congrArg (· • _) (neckLeft_eq_zero hy)).trans (zero_smul ℝ _)
      · have hy' : y ∈ upper₁₄.symm.source := P.isLowerPart₁₄.target_eq.ge (hlt hy)
        exact (congrArg (_ • ·) (h2 hy' ((P.isLowerPart₁₄.symm.apply_eq y (hlt hy)).trans_le
          hy))).trans (smul_zero _)
  · refine (congrArg IsCompactOperator (funext fun J => ?_)).mp
      (F₂.isCompactOperator_of_forall_eq_zero (C := C₃ ∘L s.cutLp V) isCompact_univ
        fun J w hJ hw => ?_)
    · show C₃ (s.cutLp V (F₂.jetValue J)) = C₃ (F₃.jetValue (s.cutJets _ J)) - s.cutLp W 0
      rw [map_zero, sub_zero, s.jetValue_cutJets]
    · have h1 : F₂.jetValue J = 0 := Lp.ext (hJ.fst_ae_eq.trans (EventuallyEq.trans
        (.of_forall fun x => hw x (mem_univ x)) (Lp.coeFn_zero V 2 T₂.volume).symm))
      rw [h1, map_zero]

end FurtherProofs.InstantonKnot
