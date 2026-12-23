/-
The subdivision of an Euler chain: the version of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.EulerStructure.Basic
import Canon.Lemmas.Links2.Proofs.EulerStructure.Subdivision
import Canon.Other.Proofs.Manifold.Torsion.SubdivisionEuler
import Canon.Published2.EulerStructure.Subdivide

/-!
# The subdivision of an Euler chain

Officially an Euler chain is subdivided along any system of paths to the cells of the subdivision.
The proofs take one such system, the segments in the old cells to the centres of the new ones.

## Main results

* `Published2.Links.EulerStructure.eulerChainEquiv_subdivide`: the subdivided Euler chain of the
  proofs is the official one along these segments.
-/

open AlgebraicTopology Topology

noncomputable section

namespace Published2.Links.EulerStructure

variable {X : Type} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : RelCWComplex.Finite (Set.univ : Set X)] (X' : Canon.CellularSubdivision X)
  (ξ : Canon.EulerChain X)

/-- The segments from the points of an Euler chain to the centres of the cells of a subdivision, as
an official system of paths. -/
def segmentPaths :
    Published2.EulerStructure.SubdivisionPaths (fin := fin) X'.cw (eulerChainEquiv X ξ) where
  path b := Canon.Hurewicz.pathSimplex (Canon.EulerChain.carrierSegment X' ξ b)
  exists_range_subset b := ⟨X'.carrier b, by
    rintro _ ⟨t, rfl⟩
    exact Canon.cellSegment_mem (ξ.point_mem _) (X'.center_mem_carrier b) _, by
    simp [Canon.Hurewicz.pathSimplex, stdSimplex.vertex, eulerChainEquiv]⟩
  vertex_one_mem b := by
    have h : Canon.Hurewicz.pathSimplex (Canon.EulerChain.carrierSegment X' ξ b)
        (stdSimplex.vertex 1) = X'.center b := by
      simp [Canon.Hurewicz.pathSimplex, stdSimplex.vertex]
    rw [h]
    exact (ξ.subdivide X').point_mem b

/-- **The subdivision of an Euler chain** in the proofs is the official one along the segments to
the centres of the new cells, for all finite cellular subdivisions of a finite CW space. -/
theorem eulerChainEquiv_subdivide :
    eulerChainEquiv X'.Space (ξ.subdivide X') =
      Published2.EulerStructure.subdivide (fin' := X'.finite_space)
        (cellularSubdivisionEquiv cw X').2.1 (eulerChainEquiv X ξ) (segmentPaths X' ξ) := by
  have hp (b) : X'.center b = (segmentPaths X' ξ).path b (stdSimplex.vertex 1) := by
    simp [segmentPaths, Canon.Hurewicz.pathSimplex, stdSimplex.vertex]
  have hc : chainEquiv X 1 (ξ.subdivide X').chain = chainEquiv X 1 ξ.chain +
      CWComplex.signedCellSum (cw := X'.cw) fun b => simplexChain ((segmentPaths X' ξ).path b) := by
    refine (map_add (chainEquiv X 1) _ _).trans (congrArg _ ?_)
    refine (chainEquiv_finsum (X := X'.Space) 1 _).trans ?_
    exact congrArg _ (funext fun a => chainEquiv_chain _)
  unfold Published2.EulerStructure.subdivide
  show CWComplex.EulerChain.mk _ _ _ _ = CWComplex.EulerChain.mk _ _ _ _
  congr 1
  exact funext hp

end Published2.Links.EulerStructure
