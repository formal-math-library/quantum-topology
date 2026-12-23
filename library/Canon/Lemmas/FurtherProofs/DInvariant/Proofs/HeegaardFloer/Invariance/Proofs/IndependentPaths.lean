import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Independent generic sets of paths

The statement of invariance chooses one generic set of paths for each diagram, so that every pair
of paths from the two sets gives isomorphic homologies.  It follows from the nested form, for a
generic path of the first and then a generic path of the second: two generic paths of the first
are compared through a path of the second generic for both.  So the theorem of Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Theorem 1.1, follows
from its behaviour under one step between stages.

## Main results

* `FurtherProofs.DInvariant.HeegaardFloer.AnalyticDiagram.exists_sets_of_nested`: generic sets
  from the nested form. -/

open scoped Manifold ContDiff Polynomial

open Set FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

namespace AnalyticDiagram

open _root_.HeegaardFloer.AnalyticDiagram

variable {M M' : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace M'] [T2Space M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'}
  {D : AnalyticDiagram o} {D' : AnalyticDiagram o'}
  {R : D.StructurePath → D'.StructurePath → Prop}

/-- **Generic sets from the nested form**: a relation that holds for a generic first path and then
a generic second one holds for all pairs from two generic sets, once it is transitive through a
common second path. -/
theorem exists_sets_of_nested
    (htrans : ∀ J J₀ K K', R J K → R J₀ K → R J₀ K' → R J K')
    (h : D.HoldsForGenericPath fun J => D'.HoldsForGenericPath fun J' => R J J') :
    ∃ (P : D.StructurePath → Prop) (P' : D'.StructurePath → Prop),
      D.HoldsForGenericPath P ∧ D'.HoldsForGenericPath P' ∧ ∀ J J', P J → P' J' → R J J' := by
  obtain ⟨J₀, hJ₀⟩ := AnalyticBridge.exists_of_holdsForGenericPath h
  refine ⟨_, _, h, hJ₀, fun J J' hJ hJ' => ?_⟩
  obtain ⟨K, hK, hK₀⟩ :=
    AnalyticBridge.exists_of_holdsForGenericPath (holdsForGenericPath_and hJ hJ₀)
  exact htrans J J₀ K J' hK hK₀ hJ'

end AnalyticDiagram

end FurtherProofs.DInvariant.HeegaardFloer

end
