/-
Trivial bundles on the ends of a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.End
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial

/-!
# Trivial bundles on an end

On a cylindrical end of a manifold the trivial bundle is that over the cylinder.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.End.isIdentification_trivial`: the bundles correspond.
-/

open scoped ContDiff

namespace FurtherProofs.InstantonKnot

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M (n + 1)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

namespace MetricFrame.End

/-- The trivial bundles over the cylinder and over the manifold correspond. -/
theorem isIdentification_trivial (e : T.End J) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] :
    (trivial e.frame V).cylinder.IsIdentification (trivial T V) e.map :=
  cylinder_trivial (T := e.frame) (V := V) ▸ e.isIdentification.trivial

end MetricFrame.End

end FurtherProofs.InstantonKnot
