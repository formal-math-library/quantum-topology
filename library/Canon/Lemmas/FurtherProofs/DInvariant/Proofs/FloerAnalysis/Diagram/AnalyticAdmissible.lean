import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.AdmissibleWeights
import Mathlib.Tactic

/-!
# Admissible diagrams with analytic data

The finitely many marked points of a diagram with analytic data meet every region, so a periodic
domain is given by its values at them.  Lemma 4.12 of Ozsváth and Szabó becomes: the diagram is
admissible exactly when some positive areas at the marked points give every periodic domain area
zero.  An admissible diagram is weakly admissible for every `Spin^c` structure.

* `FurtherProofs.DInvariant.FloerAnalysis.AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible`
-/

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.FloerAnalysis.AnalyticAdmissible

open _root_.FloerAnalysis

open HeegaardFloer Set

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- An admissible diagram is weakly admissible for every `Spin^c` structure. -/
theorem isWeaklyAdmissible_of_isAdmissible {N : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) N} {D : AnalyticDiagram o} (h : D.IsAdmissible)
    (s : Manifold.VectorFieldClass (𝓡 3) N) :
    IsWeaklyAdmissible o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) s :=
  SpinAdmissible.isWeaklyAdmissible_of_isAdmissibleDiagram h s

end FurtherProofs.DInvariant.FloerAnalysis.AnalyticAdmissible
