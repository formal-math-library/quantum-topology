/-
The Euler structures of a cellular subdivision: the version of the proofs and the official one.
-/
import Canon.Lemmas.EulerStructure.SubdivisionImage
import Canon.Lemmas.Links2.Proofs.EulerStructure.Basic
import Canon.Lemmas.Links2.Proofs.EulerStructure.Subdivision
import Canon.Other.Proofs.Manifold.Torsion.SubdivisionEuler

/-!
# Euler structures of a cellular subdivision

The canonical bijection from the Euler structures of a finite CW space to those of a cellular
subdivision is a map in the proofs, `Canon.CellularSubdivision.eulerMap`, and officially the
relation `Topology.CWComplex.EulerStructure.IsSubdivisionImage`.  The relation is the graph of the
map.

## Main results

* `Published2.Links.EulerStructure.isSubdivisionImage_iff_eulerMap_eq`,
  `Published2.Links.EulerStructure.isSubdivisionImage_iff_eulerEquiv_eq`: the relation is the graph
  of the map.
-/

open AlgebraicTopology Topology

noncomputable section

namespace Published2.Links.EulerStructure

variable {X : Type} [TopologicalSpace X] [T2Space X] [cw : CWComplex (Set.univ : Set X)]
  [fin : RelCWComplex.Finite (Set.univ : Set X)] (X' : Canon.CellularSubdivision X)

/-- The subdivided Euler chain of the proofs defines the official image of an Euler structure. -/
theorem isSubdivisionImage_eulerMap (e : Canon.EulerStructure X) :
    CWComplex.EulerStructure.IsSubdivisionImage (X := X) (cw' := X'.cw) (cw := cw)
      (fin' := X'.finite_space) (fin := fin) (eulerStructureEquiv X e)
      (eulerStructureEquiv X'.Space (X'.eulerMap e)) := by
  obtain ⟨ξ, rfl⟩ := Quotient.exists_rep e
  refine ⟨(cellularSubdivisionEquiv cw X').2.1, eulerChainEquiv X ξ,
    eulerChainEquiv X'.Space (ξ.subdivide X'),
    fun b => Canon.Hurewicz.pathSimplex (Canon.EulerChain.carrierSegment X' ξ b), rfl, rfl,
    fun b => ⟨X'.carrier b, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact Canon.cellSegment_mem (ξ.point_mem _) (X'.center_mem_carrier b) _
  · simp [Canon.Hurewicz.pathSimplex, stdSimplex.vertex, eulerChainEquiv]
  · simp [Canon.Hurewicz.pathSimplex, stdSimplex.vertex, eulerChainEquiv,
      Canon.EulerChain.subdivide]
  · refine (map_add (chainEquiv X 1) _ _).trans (congrArg _ ?_)
    refine (chainEquiv_finsum (X := X'.Space) 1 _).trans ?_
    exact congrArg _ (funext fun a => chainEquiv_chain _)

/-- **The canonical map of Euler structures**: an Euler structure of a cellular subdivision is the
official image of an Euler structure exactly when the map of the proofs takes the one to the other.
This holds for all finite cellular subdivisions of a finite CW space. -/
theorem isSubdivisionImage_iff_eulerMap_eq (e : Canon.EulerStructure X)
    (e' : Canon.EulerStructure X'.Space) :
    CWComplex.EulerStructure.IsSubdivisionImage (X := X) (cw' := X'.cw) (cw := cw)
      (fin' := X'.finite_space) (fin := fin) (eulerStructureEquiv X e)
      (eulerStructureEquiv X'.Space e') ↔ X'.eulerMap e = e' := by
  refine ⟨fun h => (eulerStructureEquiv X'.Space).injective ?_, ?_⟩
  · exact (isSubdivisionImage_eulerMap X' e).unique h
  · rintro rfl
    exact isSubdivisionImage_eulerMap X' e

/-- **The canonical bijection of Euler structures** of the proofs has the official relation as its
graph, for all finite cellular subdivisions of a finite CW space. -/
theorem isSubdivisionImage_iff_eulerEquiv_eq (e : Canon.EulerStructure X)
    (e' : Canon.EulerStructure X'.Space) :
    CWComplex.EulerStructure.IsSubdivisionImage (X := X) (cw' := X'.cw) (cw := cw)
      (fin' := X'.finite_space) (fin := fin) (eulerStructureEquiv X e)
      (eulerStructureEquiv X'.Space e') ↔ X'.eulerEquiv e = e' :=
  isSubdivisionImage_iff_eulerMap_eq X' e e'

end Published2.Links.EulerStructure
