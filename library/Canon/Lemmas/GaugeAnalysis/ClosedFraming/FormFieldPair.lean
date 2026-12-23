import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SobolevJets

/-!
# The pair of the field of a form

* `FarTopology.InstantonClosed.toPair_formField`: the pair of the field of a form.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed Asymptotics
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The pair of the field of a form. -/
theorem toPair_formField {b : Form M} (hb : IsConnection b) :
    toPair (formField e b hb) = (0, b) := toPair_ofPair _ _

end FarTopology.InstantonClosed
