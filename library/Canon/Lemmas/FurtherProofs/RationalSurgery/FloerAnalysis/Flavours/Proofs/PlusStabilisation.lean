/-
Stabilised diagrams are plus equivalent, given one model for each multiplicity.
-/
import Canon.Lemmas.FloerAnalysis.Stab.Admissible
import Canon.Lemmas.FloerAnalysis.Stab.ModelStabilisation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.PlusMoves
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Order.CompletePartialOrder

/-!
# Stabilisation and the counts of all multiplicities

Let, for each multiplicity `N`, one model at some point in the region of the basepoint of each
admissible diagram with one basepoint have counts equivalent up to `N`; the length of the neck
may depend on `N`.  Stabilisations at two points of one region are diffeomorphic, and the point of
the connected sum crosses an upper circle by two handleslides through an admissible diagram.  So
every stabilisation is plus equivalent to the diagram (Ozsváth and Szabó, Section 10).
-/

open Set Filter Topology HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels

open _root_.FloerAnalysis
open PointedDiagram Stab

variable {D : PointedDiagram} (hk : D.k = 1) (hD : D.IsAdmissible)

/-- A model is a stabilisation at its point. -/
theorem isStabilisationAt_model {c : BoundaryCoordinates D.Surface 1}
    (hc : (c.coord 0).target = Metric.ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)) :
    IsStabilisationAt D ∅ (modelDiagram D c hc hdis) ∅ (c.point 0) := by
  have h := isStabilisation_modelDiagram D c hc hdis (disjoint_empty (c.coord 0).source)
  convert h using 1
  exact (Set.image_empty _).symm

include hk hD in
/-- A stabilisation at a point is admissible, with one basepoint. -/
theorem admissible_and_k_of_isStabilisationAt {D' : PointedDiagram} {p : D.Surface}
    (h : IsStabilisationAt D ∅ D' ∅ p) : D'.IsAdmissible ∧ D'.k = 1 := by
  have hs : D.IsStabilisation ∅ D' ∅ := (isStabilisation_iff _ _ _ _).2 ⟨p, h⟩
  exact ⟨hs.isAdmissible hD,
    (k_eq_of_isMove (Or.inr (Or.inr (Or.inr (Or.inl hs))))).trans hk⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels
