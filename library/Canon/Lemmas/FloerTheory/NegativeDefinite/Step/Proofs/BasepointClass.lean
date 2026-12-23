/-
The class of a generator as the base point of a diagram moves in its region.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.BasepointRegion
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.CompatibleFieldExists
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.FrameExists
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses

/-!
# The base point of a diagram in its region

## Main results

* `FloerAnalysis.SpinClass.exists_isGeneratorSpinClass_of_region`: all base points in a region give
  a generator the same class.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function HeegaardFloer HeegaardFloer.IsGeneratorSpinClass

noncomputable section

namespace FloerAnalysis.SpinClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]

/-- **The base point of a diagram moved in its region** leaves every generator its class. -/
theorem exists_isGeneratorSpinClass_of_region {o : Manifold.Orientation (𝓡 3) M}
    (D : AnalyticDiagram o) {R : Set D.Surface} (hR : IsPreconnected R)
    (hRα : ∀ i, Disjoint R (range (D.lower i))) (hRβ : ∀ j, Disjoint R (range (D.upper j)))
    (hz : D.basepoint ∈ R) {p : D.Surface} (hp : p ∈ R) {y : D.Generator}
    {s : Manifold.VectorFieldClass (𝓡 3) M} (hy : y ∈ D.spinGenerators s) :
    ∃ r, SymmetricProductSpace.mk r = y.1 ∧
      IsGeneratorSpinClass D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) (D.inclusion p) (D.inclusion ∘ r) s := by
  classical
  obtain ⟨r, hr, hcls⟩ := hy
  have hD := D.isDiagram.isPointed
  have hsp := hD.isHeegaardSplitting
  have : ConnectedSpace M := hsp.connectedSpace
  obtain ⟨e, he⟩ := exists_isLocalFrameOn o
  obtain ⟨w, hw⟩ := exists_isCompatibleField D
  obtain ⟨⟨a, ha, hax⟩, b, hb, hbx⟩ := y.2
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff a r).1 (hax.trans hr.symm)
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff b r).1 (hbx.trans hr.symm)
  have hC := D.isDiagram.complexStructure
  obtain ⟨hA, hB, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  refine ⟨r, hr, (isGeneratorSpinClass_iff_of_isPreconnected he hw hsp.union_eq_univ
    (fun i => hC.isEmbedding.continuous.comp (hA.continuous i))
    (fun j => hC.isEmbedding.continuous.comp (hB.continuous j)) σ τ
    (fun k => (ha (σ k)).imp fun c hc => congrArg D.inclusion (hc.trans (congrFun hσ k).symm))
    (fun k => (hb (τ k)).imp fun c hc => congrArg D.inclusion (hc.trans (congrFun hτ k).symm))
    (hR.image D.inclusion hC.isEmbedding.continuous.continuousOn)
    (fun _ ⟨q, _, hq⟩ => hC.range_eq ▸ ⟨q, hq⟩) ?_ ?_
    (mem_image_of_mem _ hz) (mem_image_of_mem _ hp) s).1 hcls⟩
  · rintro i _ ⟨q, hq, rfl⟩ ⟨c, hc⟩
    exact disjoint_left.1 (hRα i) hq ⟨c, hC.isEmbedding.injective hc⟩
  · rintro j _ ⟨q, hq, rfl⟩ ⟨c, hc⟩
    exact disjoint_left.1 (hRβ j) hq ⟨c, hC.isEmbedding.injective hc⟩

end FloerAnalysis.SpinClass

end
