/-
The tori of a balanced diagram on the capped surface.
-/
import Canon.Lemmas.Sutured.CappedDiagram.Counts

/-!
# The tori of a balanced diagram on the capped surface

A tuple of points in the domain of a capping lies on a torus of the closed surface exactly when it
lies on that torus of the diagram.

## Main results

* `FarFloer.Transfer.mapPoints_mem_torus_iff`: the tori correspond.
-/

open scoped Manifold ContDiff Topology
open Set Function SymmetricProductSpace HeegaardFloer FloerAnalysis Sutured

noncomputable section

namespace FarFloer.Transfer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {K : Set D.Surface} (C : D.Capping K)

/-- The tori on the closed surface are those of the diagram, in the image. -/
theorem mapPoints_mem_torus_iff {p : D.SymProduct}
    (hp : p ∈ (Stab.mapPoints D.size C.map).source) :
    (Stab.mapPoints D.size C.map p ∈ torus (range ∘ C.lower) ↔ p ∈ torus (range ∘ D.lower)) ∧
      (Stab.mapPoints D.size C.map p ∈ torus (range ∘ C.upper) ↔
        p ∈ torus (range ∘ D.upper)) := by
  obtain ⟨⟨hla, hla', -, -⟩, ⟨hua, hua', -, -⟩⟩ := C.torus_facts
  refine ⟨⟨fun h => ?_, fun h => hla h⟩, fun h => ?_, fun h => hua h⟩
  · rw [← (Stab.mapPoints D.size C.map).left_inv hp]
    exact hla' h
  · rw [← (Stab.mapPoints D.size C.map).left_inv hp]
    exact hua' h

end FarFloer.Transfer
