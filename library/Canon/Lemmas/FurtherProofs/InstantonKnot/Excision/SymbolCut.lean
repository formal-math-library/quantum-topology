/-
Cutting off commutes with operators of first order up to compact operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.CutCompact
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Homotopy

/-!
# Cutting off operators with variable symbols

Let two manifolds with bundles have a part in common.  If the symbols of two operators of first
order agree there, then the operators commute with a cut-off on this part, up to compact operators.
Terms of lower order do not matter if the support of the cut-off is compact, or if the cut-off is
one off a compact set and both operators live on the same manifold.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff.isCompactOperator_fieldMulL_sub`: the
  principal parts.
* `FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff.isCompactOperator_lowerTerm_sub`,
  `FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff.isCompactOperator_lowerTerm_sub_of_eq`:
  the terms of lower order.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold
open FurtherProofs.PropertyP (lpSmul coeFn_lpSmul)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] [T2Space N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M} {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T' V}
  {b : F.jets →L[ℝ] Lp W 2 T.volume} {b' : F'.jets →L[ℝ] Lp W 2 T'.volume} {K : Set M}

namespace MetricFrame.IsSharedCutoff

omit [FiniteDimensional ℝ W] in
/-- **Operators whose symbols agree on a common part** commute with cutting off up to compact
operators. -/
theorem isCompactOperator_fieldMulL_sub (h : T'.IsSharedCutoff T j δ χ χ')
    (hF : F'.IsIdentification F j) (hK : IsCompact K)
    (hχ : ∀ y ∉ K, ∀ i, frameDeriv T.frame i χ' y = 0)
    {σ : M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W} (hσ : MemLp σ ∞ T.volume)
    {σ' : N → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W} (hσ' : MemLp σ' ∞ T'.volume)
    (hs : ∀ x, χ x ≠ 0 → σ' x = σ (j x))
    (hb : IsCompactOperator (b' ∘L h.cutJets hF - h.cutLp W ∘L b)) :
    IsCompactOperator ((fieldMulL T'.volume σ' hσ' ∘L F'.jetGradient + b') ∘L h.cutJets hF -
      h.cutLp W ∘L (fieldMulL T.volume σ hσ ∘L F.jetGradient + b)) := by
  have h1 := ((h.isCompactOperator_jetGradient_sub hF hK hχ).clm_comp
    (fieldMulL T'.volume σ' hσ')).add hb
  have h2 (f : Lp (PiLp 2 fun _ : Fin n => V) 2 T.volume) :
      fieldMulL T'.volume σ' hσ' (h.cutLp _ f) = h.cutLp W (fieldMulL T.volume σ hσ f) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_fieldMulL hσ' (h.cutLp _ f), h.coeFn_cutLp f,
      h.coeFn_cutLp (fieldMulL T.volume σ hσ f),
      h.toIsIdentification.ae_comp (coeFn_fieldMulL hσ f)] with x e1 e2 e3 e4
    rw [e1, e2, e3, map_smul]
    by_cases hx : χ x = 0
    · rw [hx, zero_smul, zero_smul]
    · rw [hs x hx, e4 (not_imp_comm.1 h.eq_zero hx)]
  refine (congrArg IsCompactOperator (funext fun J => ?_)).mp h1
  show fieldMulL T'.volume σ' hσ' (F'.jetGradient (h.cutJets hF J) - h.cutLp _ (F.jetGradient J)) +
    (b' (h.cutJets hF J) - h.cutLp W (b J)) =
      fieldMulL T'.volume σ' hσ' (F'.jetGradient (h.cutJets hF J)) + b' (h.cutJets hF J) -
        h.cutLp W (fieldMulL T.volume σ hσ (F.jetGradient J) + b J)
  rw [map_sub, h2, map_add]
  abel

omit [BoundarylessManifold I M] in
/-- **Terms of lower order** commute with a compactly supported cut-off up to compact operators. -/
theorem isCompactOperator_lowerTerm_sub (h : T'.IsSharedCutoff T j δ χ χ')
    (hF : F'.IsIdentification F j) (hc : HasCompactSupport χ) (hc' : HasCompactSupport χ')
    (hb : F.IsLowerTerm b) (hb' : F'.IsLowerTerm b') :
    IsCompactOperator (b' ∘L h.cutJets hF - h.cutLp W ∘L b) := by
  obtain ⟨θ, hθ, hθc, hθ1⟩ := T'.exists_isBoundedCutoff hc
  obtain ⟨θ', hθ', hθc', hθ1'⟩ := T.exists_isBoundedCutoff hc'
  have h1 (J : F.jets) : F'.jetSmul hθ (h.cutJets hF J) = h.cutJets hF J := by
    refine MetricBundle.jets_induction (P := fun J => F'.jetSmul hθ (h.cutJets hF J) =
      h.cutJets hF J) (isClosed_eq ((F'.jetSmul hθ).continuous.comp (h.cutJets hF).continuous)
        (h.cutJets hF).continuous) (fun J w _ hJ => Subtype.ext ?_) J
    have h2 := h.isJet_cutJets hF hJ
    have h3 : F'.IsJet (F'.jetSmul hθ (h.cutJets hF J)).1 fun x => θ x • χ x • w (j x) :=
      h2.smulJet hθ
    refine h3.eq ((congrArg (F'.IsJet _) (funext fun x => ?_)).mp h2)
    by_cases hx : x ∈ tsupport χ
    · rw [(hθ1 x hx).self_of_nhds, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, smul_zero]
  have h2 (f : Lp W 2 T.volume) : h.cutLp W (lpSmul W hθ' f) = h.cutLp W f := by
    refine Lp.ext ?_
    filter_upwards [h.coeFn_cutLp (lpSmul W hθ' f), h.coeFn_cutLp f,
      h.toIsIdentification.ae_comp (coeFn_lpSmul hθ' f)] with x e1 e2 e3
    rw [e1, e2]
    by_cases hx : x ∈ j.source
    · rw [e3 hx]
      by_cases hx' : j x ∈ tsupport χ'
      · rw [(hθ1' _ hx').self_of_nhds, one_smul]
      · rw [← h.apply_eq x hx, image_eq_zero_of_notMem_tsupport hx', zero_smul, zero_smul]
    · rw [h.eq_zero hx, zero_smul, zero_smul]
  refine (congrArg IsCompactOperator (funext fun J => ?_)).mp
    (((hb'.isCompactOperator_comp_jetSmul hθ hθc).comp_clm (h.cutJets hF)).sub
      ((hb.isCompactOperator_lpSmul_comp hθ' hθc').clm_comp (h.cutLp W)))
  show b' (F'.jetSmul hθ (h.cutJets hF J)) - h.cutLp W (lpSmul W hθ' (b J)) =
    b' (h.cutJets hF J) - h.cutLp W (b J)
  rw [h1, h2]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
private theorem smul_comp_eq {X : Type*} [AddCommGroup X] [Module ℝ X]
    {i : OpenPartialHomeomorph M M} {φ φ' : M → ℝ} (h : T.IsSharedCutoff T i δ φ φ')
    (hi : ∀ x ∈ i.source, i x = x) (w : M → X) (x : M) :
    φ x • w (i x) = w x - (1 - φ x) • w x := by
  by_cases hx : x ∈ i.source
  · rw [hi x hx]
    module
  · rw [h.eq_zero hx]
    module

/-- **Terms of lower order** commute with a cut-off which is one off a compact set, up to compact
operators. -/
theorem isCompactOperator_lowerTerm_sub_of_eq {i : OpenPartialHomeomorph M M} {φ φ' : M → ℝ}
    (h : T.IsSharedCutoff T i δ φ φ') (hF : F.IsIdentification F i) (hi : ∀ x ∈ i.source, i x = x)
    (hc : HasCompactSupport fun x => 1 - φ x) (hb : F.IsLowerTerm b) :
    IsCompactOperator (b ∘L h.cutJets hF - h.cutLp W ∘L b) := by
  have hθ : IsBoundedCutoff T.frame fun x => 1 - φ x :=
    MetricBundle.isBoundedCutoff_of_hasCompactSupport T (contMDiff_const.sub h.contMDiff) hc
  have h1 (J : F.jets) : h.cutJets hF J = J - F.jetSmul hθ J := by
    refine MetricBundle.jets_induction (P := fun J => h.cutJets hF J = J - F.jetSmul hθ J)
      (isClosed_eq (h.cutJets hF).continuous (continuous_id.sub (F.jetSmul hθ).continuous))
        (fun J w _ hJ => Subtype.ext ?_) J
    have h3 : F.IsJet (F.jetSmul hθ J).1 fun x => (1 - φ x) • w x := hJ.smulJet hθ
    exact (h.isJet_cutJets hF hJ).eq
      ((congrArg (F.IsJet _) (funext fun x => (h.smul_comp_eq hi w x).symm)).mp (hJ.sub h3))
  have h2 (f : Lp W 2 T.volume) : h.cutLp W f = f - lpSmul W hθ f := by
    refine Lp.ext ?_
    filter_upwards [h.coeFn_cutLp f, coeFn_lpSmul hθ f, Lp.coeFn_sub f (lpSmul W hθ f)]
      with x e1 e2 e3
    rw [e1, e3, Pi.sub_apply, e2, h.smul_comp_eq hi]
  refine (congrArg IsCompactOperator (funext fun J => ?_)).mp
    ((hb.isCompactOperator_lpSmul_comp hθ hc).sub (hb.isCompactOperator_comp_jetSmul hθ hc))
  show lpSmul W hθ (b J) - b (F.jetSmul hθ J) = b (h.cutJets hF J) - h.cutLp W (b J)
  rw [h1, h2, map_sub]
  abel

end MetricFrame.IsSharedCutoff

end FurtherProofs.InstantonKnot
