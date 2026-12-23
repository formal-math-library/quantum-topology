/-
The diagram of a decomposed sutured manifold on the decomposed surface.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.CopyDiagram
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.CutEdge
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.CutTransfer
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.KeptPoints

/-!
# The decomposed diagram

The compact cut model of an adapted surface is carried onto the cut by the cut map, with its annuli
about the core of the band, so its diagram on the decomposed surface is one of every balanced
decomposition.

## Main results

* `FarFloer.Sutured.exists_decomposedDiagram`
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured _root_.Sutured.BalancedDiagram

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'} {S : DecomposingSurface γ}
  {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}

/-- **The decomposed diagram.**  A balanced decomposition along a surface adapted to a diagram has
a diagram on the decomposed surface, with the lifts of the circles. -/
theorem exists_decomposedDiagram (hγ' : γ'.IsBalanced) (ha : D.IsAdaptedTo C S)
    (hdec : S.IsDecomposition γ') :
    ∃ (D' : BalancedDiagram γ') (hd : D'.size = D.size) (e : D'.Surface ≃ₜ C.Decomposed),
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (C.proj ∘ e) ∧
      (∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k)) ∧
      ∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k) := by
  obtain ⟨K⟩ := exists_cutData ha
  obtain ⟨MN, _, _, _, _, _, oN, γN, em, a, hK⟩ := K.exists_modelCopy
  obtain ⟨DN, hd, E, hE, hEl, hEu⟩ := CutData.exists_diagram hK
  set Y := K.region ∩ {x | 1 / 2 ≤ K.radius x} ∩ {x | |K.level x| ≤ 1 / 4}
  have hY : IsCompact Y := by
    refine K.isCompact_region.of_isClosed_subset ?_ fun x hx => hx.1.1
    have hR : IsClosed (K.region ∩ {x | 1 / 2 ≤ K.radius x}) :=
      (K.isCutModel.continuousOn_piece.mono fun _ hx => hx.1).preimage_isClosed_of_isClosed
        K.isCompact_region.isClosed isClosed_Ici
    exact ((K.continuousOn_level.mono inter_subset_left).abs).preimage_isClosed_of_isClosed hR
      isClosed_Iic
  obtain ⟨G, ι, hG, hι, hpos, hGι⟩ :=
    exists_cutStretch (S := S) D.tori_eq_empty hY fun x hx => hx.1.1.1
  obtain ⟨hc, hc4⟩ := hK.width_lt_steep
  obtain ⟨f, hf⟩ := K.exists_cutMap hc hc4 hG
  have hcont : Continuous (f ∘ em) :=
    hf.continuousOn.comp_continuous hK.contMDiff.continuous hK.apply_mem
  have hinj : Injective (f ∘ em) := fun x y he =>
    hK.isEmbedding.injective (hf.injOn hc hc4 hG (hK.apply_mem x) (hK.apply_mem y) he)
  have hrange : range (f ∘ em) = S.cut := by rw [range_comp, hK.range_eq, hf.image_eq hc hc4 hG]
  obtain ⟨k, φ, hk, hk01, hφ, hcore, hupper, hlower, hside⟩ := hf.exists_collarData hK hG
  have hkeep := K.exists_keptPoints hK (f := f ∘ em) hι hpos fun x hR hl =>
    (hf.apply_kept (hK.apply_mem x) hR hl).trans (hGι ⟨⟨hK.apply_mem x, hR⟩, hl⟩)
  obtain ⟨D', hd', e, he, hel, heu⟩ := exists_diagram_of_cutMap D.tori_eq_empty hdec hγ'
    (hcont.isClosedEmbedding hinj).isEmbedding hrange hk hk01 φ hφ hcore hupper hlower hside hkeep
    DN
  refine ⟨D', hd'.trans hd, e.trans E, ?_, fun j => ?_, fun j => ?_⟩
  · exact hE.comp he
  · show (E ∘ e) '' _ = _
    rw [image_comp, hel j, hEl]
    rfl
  · show (E ∘ e) '' _ = _
    rw [image_comp, heu j, hEu]
    rfl

end FarFloer.Sutured

end
