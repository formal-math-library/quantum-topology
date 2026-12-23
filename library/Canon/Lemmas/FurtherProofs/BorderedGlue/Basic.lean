/-
Glued diagrams of a left piece and a right piece.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.BorderedFloer.Gluing.Generators
import Canon.Lemmas.FloerApplications.Based.Diagram
import Canon.Lemmas.FloerTheory.BorderedMoves.Curves

/-!
# Glued diagrams

A left piece of positive genus and a right piece, with boundaries that match, form a based diagram
of the glued surface.

## Main definitions

* `FurtherProofs.BorderedGlue.gluedBased`: the glued diagram as a based diagram.
* `FurtherProofs.BorderedGlue.shrinkTo`: a smaller chart at the puncture.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing FarFloer.Based

noncomputable section

namespace FurtherProofs.BorderedGlue

variable {k : ℕ} {W : PointedMatchedCircle k}

/-- The glued diagram, without the count of circles. -/
@[reducible] def gluedBased (L : AnalyticBorderedDiagram W.reverse) [NeZero L.genus]
    (H : AnalyticBorderedDiagram W) : BasedDiagram :=
  let D := gluedDiagram L H (Nat.add_pos_left (NeZero.pos L.genus) _)
  { genus := D.genus
    k := D.k
    d := D.d
    d_pos := D.d_pos
    Surface := D.Surface
    isOfType := D.isOfType
    lower := D.lower
    upper := D.upper
    w := D.w
    lower_isSmoothEmbedding := D.lower_isSmoothEmbedding
    upper_isSmoothEmbedding := D.upper_isSmoothEmbedding
    lower_disjoint := D.lower_disjoint
    upper_disjoint := D.upper_disjoint
    transverse := D.transverse
    w_injective := D.w_injective
    w_notMem := D.w_notMem
    lower_component := D.lower_component
    upper_component := D.upper_component }

/-- The diagram with the chart at the puncture shrunk to the radius `s`. -/
def shrinkTo (H : AnalyticBorderedDiagram W) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    AnalyticBorderedDiagram W :=
  ((FloerTheory.BorderedMoves.AlphaCurves.self H).shrink hs.1 hs.2).diagram
    ((FloerTheory.BorderedMoves.BetaCurves.self H).shrink hs.2) hs H.transverse

end FurtherProofs.BorderedGlue

end
