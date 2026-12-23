/-
The instanton homology of a marked manifold is finite dimensional.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.ClosedFinite
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves

/-!
# Finite-dimensional instanton homology

## Main results

* `InstantonKnot.Marked.finiteDimensional_homology`
-/

open Module InstantonFloer.Admissible

namespace FurtherProofs.InstantonKnot

/-- **The instanton homology of a marked manifold is finite dimensional** for all data. -/
theorem Marked.finiteDimensional_homology {A : Marked} {a : FloerData A.orientation A.curve}
    (d : OrientationData a) : FiniteDimensional ℂ d.homology := by
  have := GaugeAnalysis.finite_criticalClass_of_isTransverseCurve a A.isTransverseCurve
  exact Module.Finite.quotient ℂ _

end FurtherProofs.InstantonKnot
