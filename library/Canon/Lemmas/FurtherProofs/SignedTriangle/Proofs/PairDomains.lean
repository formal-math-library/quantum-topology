/-
Lemmas only: the periodic domains of the pairs of a multi-diagram.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.DiagramPeriodic

/-!
# The periodic domains of pairs of rational homology spheres

A pair of a multi-diagram with one basepoint that is a diagram of a rational homology sphere has
no periodic domain but zero.

## Main results

* `FurtherProofs.SignedTriangle.periodicDomain_eq_zero_pair`: the periodic domains.
-/

open scoped Manifold ContDiff ENNReal
open Set Function HeegaardFloer Manifold3 FloerAnalysis

noncomputable section

namespace FurtherProofs.SignedTriangle

variable {N : ℕ} {D : MultiDiagram N} {a b : Fin N} {hab : a ≠ b} {Y : Type*} [TopologicalSpace Y]
  [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
  (hk : D.k = 1) (hD : (D.pair a b hab).IsDiagramOf o) (hY : IsRationalHomologySphere (𝓡 3) Y)

include hk hD hY

omit [CompactSpace Y] in
/-- **A pair that is a diagram of a rational homology sphere has no periodic domain but zero.** -/
theorem periodicDomain_eq_zero_pair {f : D.Surface → ℤ}
    (hf : IsPeriodicDomain univ (circleSet (D.curve a)) (circleSet (D.curve b)) (range D.w) f) :
    ∀ p ∉ circleSet (D.curve a) ∪ circleSet (D.curve b), f p = 0 := by
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  exact hD.eq_zero_of_forall_isNull hk (Diag.isNull_of_isRationalHomologySphere hY) hf

end FurtherProofs.SignedTriangle

end
