/-
Generic paths and empty sets of generators of a diagram with analytic data.
-/
import Canon.HeegaardFloer.IntegralHomology
import Canon.Lemmas.FloerAnalysis.MINUS.PointedGenericPath
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection

/-!
# Generic paths of a diagram with analytic data

Properties that hold for a generic path of a diagram near the complex structure, each on its own
open set of structures, hold together on the intersection of these sets, so for some path
together.  Without generators the complexes of every path are zero.

## Main results

* `HeegaardFloer.AnalyticDiagram.holdsForGenericPath_and`: two generic properties together.
* `HeegaardFloer.AnalyticDiagram.subsingleton_integralHomology`: no generators, no homology.
-/

open Set
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace HeegaardFloer.AnalyticDiagram

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o} {P Q : D.StructurePath → Prop}

/-- A consequence of a generic property is generic. -/
theorem holdsForGenericPath_mono (hP : D.HoldsForGenericPath P) (h : ∀ J, P J → Q J) :
    D.HoldsForGenericPath Q :=
  let ⟨U, hU, hU0, G, hG, hd, hGP⟩ := hP
  ⟨U, hU, hU0, G, hG, hd, fun J hJ => h _ (hGP J hJ)⟩

/-- **Two properties that hold for a generic path hold together for a generic path.** -/
theorem holdsForGenericPath_and (hP : D.HoldsForGenericPath P) (hQ : D.HoldsForGenericPath Q) :
    D.HoldsForGenericPath fun J => P J ∧ Q J := by
  obtain ⟨U, hUo, hU0, G, hG, hGd, hGP⟩ := hP
  obtain ⟨U', hUo', hU0', G', hG', hGd', hGQ⟩ := hQ
  refine ⟨U ∩ U', hUo.inter hUo', ⟨hU0, hU0'⟩, ?_⟩
  set T : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct) :=
    {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric F}
  obtain ⟨F, hF⟩ := D.exists_isNearlySymmetric
  have : CompactSpace D.Surface := by
    have hC := D.isDiagram.complexStructure
    have := hC.isHeegaardSplitting.compactSpace
    refine ⟨hC.isEmbedding.isCompact_iff.2 ?_⟩
    rw [image_univ, hC.range_eq]
    exact (hC.isHeegaardSplitting.isClosed_fst.inter hC.isHeegaardSplitting.isClosed_snd).isCompact
  have : BaireSpace (nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric T) := by
    rw [HoldsForGenericPath.nearlySymmetricPaths_eq_setOf D.exists_isNearlySymmetric]
    exact FloerAnalysis.baireSpace_isNearlySymmetricPathFor hF.1.2.2.1 hF.1.2.2.2.1
  -- the paths in a smaller open set are open among those in a larger one
  have key : ∀ V W : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct),
      IsOpen V → ∀ hVW : nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric
          (T ∩ V) ⊆ nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric W,
        (∀ J ∈ nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric W,
          ∀ s ∈ Icc (0 : ℝ) 1, J s ∈ T) →
        Topology.IsOpenEmbedding (Set.inclusion hVW) := fun V W hV hVW hT => by
    refine ⟨Topology.IsEmbedding.inclusion hVW, ?_⟩
    rw [Set.range_inclusion]
    convert FloerAnalysis.AnalyticBridge.isOpen_setOf_forall_mem
      (fun J (hJ : J ∈ nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric W) =>
        hJ.1.1) hV using 1
    ext J
    exact ⟨fun h s hs => (h.2 s hs).2, fun h => ⟨J.2.1, fun s hs => ⟨hT _ J.2 s hs, h s hs⟩⟩⟩
  have hUU : ∀ V : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct),
      U ∩ U' ⊆ V → nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric
        (T ∩ (U ∩ U')) ⊆ nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric
          (T ∩ V) :=
    fun V hV J hJ => ⟨hJ.1, fun s hs => ⟨(hJ.2 s hs).1, hV (hJ.2 s hs).2⟩⟩
  have hsub : nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric
      (T ∩ (U ∩ U')) ⊆ nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric T :=
    fun J hJ => ⟨hJ.1, fun s hs => (hJ.2 s hs).1⟩
  have := (key _ T (hUo.inter hUo') hsub fun J hJ => hJ.2).baireSpace
  have hT : ∀ V, ∀ J ∈ nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric
      (T ∩ V), ∀ s ∈ Icc (0 : ℝ) 1, J s ∈ T := fun V J hJ s hs => (hJ.2 s hs).1
  have e := key _ _ (hUo.inter hUo') (hUU U inter_subset_left) (hT U)
  have e' := key _ _ (hUo.inter hUo') (hUU U' inter_subset_right) (hT U')
  exact ⟨_, (hG.preimage e.continuous).inter (hG'.preimage e'.continuous),
    (hGd.preimage e.isOpenMap).inter_of_Gδ (hG.preimage e.continuous) (hG'.preimage e'.continuous)
      (hGd'.preimage e'.isOpenMap),
    fun J hJ => ⟨hGP _ hJ.1, hGQ _ hJ.2⟩⟩

/-- Without generators the homology over the integers is zero. -/
theorem subsingleton_integralHomology (or : D.Orientations) (J : D.StructurePath) (f : Flavour)
    {G : Set D.Generator} (hG : ¬ G.Nonempty) : Subsingleton (D.integralHomology or J f G) := by
  have : IsEmpty G := ⟨fun x => hG ⟨x.1, x.2⟩⟩
  have h : Subsingleton (Module.AEval' (lowerLevel ℤ G f.levels)) :=
    (Module.AEval'.of (lowerLevel ℤ G f.levels)).surjective.subsingleton
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
  exact congrArg _ (Subtype.ext (h.elim _ _))

end HeegaardFloer.AnalyticDiagram

end
