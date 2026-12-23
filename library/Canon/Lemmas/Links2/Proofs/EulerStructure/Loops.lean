import Canon.Lemmas.Links2.Proofs.EulerStructure.Basic
import Canon.Published2.Homology.Hurewicz

/-!
# The homology class of a loop

The proofs on torsion take the homology class of a loop as that of one singular simplex. It is the
value of the Hurewicz map.

## Main results

* `homologyEquiv_loopCycleClass`: the class of a loop.
-/

open AlgebraicTopology

namespace Published2.Links.EulerStructure

/-- **The class of a loop** in the first homology is its image under the Hurewicz map. -/
theorem homologyEquiv_loopCycleClass {X : Type} [TopologicalSpace X] {x : X} (p : Path x x) :
    homologyEquiv X 1 (Canon.loopCycleClass p) =
      (Homology.hurewiczMap x (FundamentalGroup.fromPath (.mk p))).toAdd := by
  have hc := Homology.isCycle_ofSimplex_loop p
  refine (homologyEquiv_cycleClass _ _ ?_).trans (cycleClass_of_isCycle ℤ 1 _ hc).symm
  refine (iCycles_moduleCatCyclesIso_inv ℤ 1 _ hc).trans ?_
  exact (singularChainComplexB.ofSimplex_int _).trans (chainEquiv_chain _).symm

end Published2.Links.EulerStructure
