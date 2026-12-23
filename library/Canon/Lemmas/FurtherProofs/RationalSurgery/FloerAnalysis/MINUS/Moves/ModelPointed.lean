/-
The model of the stabilisation of a doubly pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.MoveChain
import Canon.Lemmas.FloerAnalysis.Stab.ModelStabilisation
import Mathlib.Order.CompletePartialOrder

/-!
# The stabilised model of a doubly pointed diagram

A coordinate disc away from the circles and the marked points gives a model of the stabilisation
that carries both marked points.

## Main definitions

* `FloerAnalysis.MinusMoves.modelPointed`: the model with both marked points.
-/

open Set HeegaardFloer
open scoped Manifold

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves

open _root_.FloerAnalysis
open PointedDiagram Stab

/-- The model of the stabilisation of a doubly pointed diagram in a coordinate, with both
marked points carried over. -/
@[reducible] def modelPointed (P : DoublyPointed) (c : BoundaryCoordinates P.D.Surface 1)
    (hc : (c.coord 0).target = Metric.ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper ∪ range P.D.w)) :
    DoublyPointed :=
  ⟨modelDiagram P.D c hc hdis, P.m, P.k_eq_one, oldMap c P.z⟩

/-- The model is a stabilisation at its point. -/
theorem isStabilisationAt_modelPointed (P : DoublyPointed) {c : BoundaryCoordinates P.D.Surface 1}
    (hc : (c.coord 0).target = Metric.ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper ∪ range P.D.w))
    (hz : P.z ∉ (c.coord 0).source) :
    IsStabilisationAt P.D {P.z} (modelPointed P c hc hdis).D {(modelPointed P c hc hdis).z}
      (c.point 0) :=
  @image_singleton _ _ (oldMap c) P.z ▸
    isStabilisation_modelDiagram P.D c hc hdis (Set.disjoint_singleton_right.2 hz)

end FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves
