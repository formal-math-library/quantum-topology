/-
Generic paths of a diagram are the residual ones in every small open set of structures.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.PointedGenericPath
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection
import Mathlib.Topology.Baire.BaireMeasurable

/-!
# Generic paths and residual sets

The open set of structures near the complex structure from which a generic path is taken may be
replaced by any smaller one: the paths inside the smaller set are open among all, and the property
holds for a residual set of them.

## Main result

* `HeegaardFloer.AnalyticDiagram.holdsForGenericPath_iff_residual`: a property holds for a generic
  path if and only if it holds off a meagre set of paths in every small open set of structures.
-/

open Filter Set
open scoped Manifold ContDiff Topology

namespace HeegaardFloer.AnalyticDiagram

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- The nearly symmetric paths inside an open set of structures are open among those inside a
larger set. -/
theorem isOpenEmbedding_inclusion
    {U W : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)} (hU : IsOpen U)
    (h : nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric U ⊆
      nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric W) :
    Topology.IsOpenEmbedding (Set.inclusion h) := by
  refine ⟨Topology.IsEmbedding.inclusion h, ?_⟩
  rw [Set.range_inclusion]
  convert FloerAnalysis.AnalyticBridge.isOpen_setOf_forall_mem
    (fun J (hJ : J ∈ nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric W) =>
      hJ.1.1) hU using 1
  ext J
  exact ⟨fun h => h.2, fun h => ⟨J.2.1, h⟩⟩

/-- **Generic paths are residual.**  A property holds for a generic path near the complex structure
if and only if, in every small enough open set `U` of structures, it holds for a residual set of
the nearly symmetric paths inside `U`. -/
theorem holdsForGenericPath_iff_residual {P : D.StructurePath → Prop} :
    D.HoldsForGenericPath P ↔ ∀ᶠ U in (𝓝 (complexStructure D.SymProduct)).smallSets, IsOpen U →
      ∀ᶠ J in residual (nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric U),
        P J.1 := by
  have hT (U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)) :
      HoldsForGenericPath.model SymmetricProductSpace.mk D.nearDiagonal D.metric
        ({F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal
          D.metric F} ∩ U) P ↔
      ∃ G : Set (nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric U),
        IsGδ G ∧ Dense G ∧ ∀ J ∈ G, P J.1 := by
    have hset : nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric
        ({F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal
          D.metric F} ∩ U) =
        nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric U := Set.ext fun J =>
      ⟨fun hJ => ⟨hJ.1, fun s hs => (hJ.2 s hs).2⟩, fun hJ => ⟨hJ.1, fun s hs =>
        ⟨((HoldsForGenericPath.nearlySymmetricPaths_eq_setOf D.exists_isNearlySymmetric).ge
          hJ.1).2 s hs, hJ.2 s hs⟩⟩⟩
    unfold HoldsForGenericPath.model
    rw [hset]
  constructor
  · rintro ⟨U, hU, h0, hG⟩
    obtain ⟨G, hG, hd, hGP⟩ := (hT U).1 hG
    refine eventually_smallSets.2 ⟨U, hU.mem_nhds h0, fun W hW hWo => ?_⟩
    have e := D.isOpenEmbedding_inclusion hWo (W := U) fun J hJ =>
      ⟨hJ.1, fun s hs => hW (hJ.2 s hs)⟩
    exact ((tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually
      (residual_of_dense_Gδ hG hd)).mono fun J hJ => hGP _ hJ
  · intro h
    obtain ⟨W, hW, h⟩ := eventually_smallSets.1 h
    have e := D.isOpenEmbedding_inclusion (isOpen_interior (s := W)) (W := univ) fun J hJ =>
      ⟨hJ.1, fun s hs => mem_univ _⟩
    have : BaireSpace
        (nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric univ) := by
      obtain ⟨F, hF⟩ := D.exists_isNearlySymmetric
      have : CompactSpace D.Surface := by
        have hC := D.isDiagram.complexStructure
        have := hC.isHeegaardSplitting.compactSpace
        refine ⟨hC.isEmbedding.isCompact_iff.2 ?_⟩
        rw [image_univ, hC.range_eq]
        exact (hC.isHeegaardSplitting.isClosed_fst.inter
          hC.isHeegaardSplitting.isClosed_snd).isCompact
      rw [show nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric univ =
        {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J} from
          Set.ext fun J => and_iff_left fun _ _ => mem_univ _]
      exact FloerAnalysis.baireSpace_isNearlySymmetricPathFor hF.1.2.2.1 hF.1.2.2.2.1
    have := e.baireSpace
    obtain ⟨G, hG, hd, hGP⟩ := eventually_residual.1 (h _ interior_subset isOpen_interior)
    exact ⟨_, isOpen_interior, mem_interior_iff_mem_nhds.2 hW, (hT _).2 ⟨G, hG, hd, hGP⟩⟩

end HeegaardFloer.AnalyticDiagram
