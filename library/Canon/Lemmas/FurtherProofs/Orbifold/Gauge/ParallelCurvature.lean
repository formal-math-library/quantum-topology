/-
Parallel maps and the curvature over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleCurvature

/-!
# Parallel maps commute with the curvature over orbifolds

A linear map of the fibres which commutes with the connections commutes with their curvature, as it
does so on the manifold.

## Main results

* `FurtherProofs.Orbifold.IsParallel.curvatureMap`: parallel maps.
* `FurtherProofs.Orbifold.IsParallelPairing.curvatureMap`: products.
-/

open scoped Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W}

/-- **Parallel maps commute with the curvature.** -/
theorem IsParallel.curvatureMap {L : V →ₗ[ℝ] W} (hL : IsParallel F F' L) (i j : Fin n) (x : X)
    (p : V) : F'.curvatureMap i j x (L p) = L (F.curvatureMap i j x p) :=
  InstantonKnot.IsParallel.curvatureMap hL i j (lift x) p

/-- **The curvature of products.** -/
theorem IsParallelPairing.curvatureMap {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] {G : MetricBundle T U} {B : V →ₗ[ℝ] W →ₗ[ℝ] U}
    (hB : IsParallelPairing F F' G B) (i j : Fin n) (x : X) (p : V) (q : W) :
    G.curvatureMap i j x (B p q) =
      B (F.curvatureMap i j x p) q + B p (F'.curvatureMap i j x q) :=
  InstantonKnot.IsParallelPairing.curvatureMap hB i j (lift x) p q

end FurtherProofs.Orbifold
