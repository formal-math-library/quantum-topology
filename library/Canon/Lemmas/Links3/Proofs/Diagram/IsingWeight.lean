import Canon.Lemmas.Links3.Proofs.Diagram.TaitGraph
import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.IsingDoubleCable
import Canon.Published3.LinkDiagram.PottsWeight

/-!
# Crossing weights of the Ising model of a link diagram

`Canon.LinkDiagram.isingWeight` weighs a crossing by the difference of two spins modulo two.  It is
the official Potts weight for two spins, at the value of a circle.

## Main result

* `Published3.Links.IsingWeight.isingWeight_eq_pottsWeight`: the weights agree.
-/

namespace Published3.Links.IsingWeight

open Diagram.PD Published3.LinkDiagram

variable {D : Canon.UnorientedDiagram} (h : D.IsPlanar)

/-- **The crossing weights agree**: for a planar code with a shading, the weight of a crossing for
the difference of the spins of its two shaded faces is the official weight for these spins. -/
theorem isingWeight_eq_pottsWeight (s : D.Shading) (a : ℂˣ) (c : Fin D.numCrossings)
    (u v : ZMod 2) :
    Canon.LinkDiagram.isingWeight a (s.shaded (c, 0)) (u - v) =
      pottsWeight (ofUnoriented D h) (TaitGraph.shadingEquiv h s).1 a
        (Canon.bracketEval a Canon.circleValue) c u v := by
  have hp := TaitGraph.isPositiveEdge_iff h s c
  rw [Canon.UnorientedDiagram.Shading.IsPositiveEdge] at hp
  unfold Canon.LinkDiagram.isingWeight pottsWeight Canon.UnorientedDiagram.Shading.joinWeight
    joinWeight
  simp only [← hp, sub_eq_zero]
  cases s.shaded (c, 0) <;> simp

end Published3.Links.IsingWeight
