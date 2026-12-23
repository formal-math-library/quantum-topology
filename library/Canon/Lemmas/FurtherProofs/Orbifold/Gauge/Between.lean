/-
The bundle of homomorphisms between two connections over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Between
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Defect
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Recentre

/-!
# Homomorphisms between two connections over an orbifold

Let `A` and `B` be connections of a bundle of quaternion algebras over an orbifold.  The sections
`f` of this bundle are homomorphisms from `B` to `A`, with the covariant derivative
`∇f + A f - f B`, which is the defect of `f`.  They form a metric bundle.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.between hA hB`: the bundle.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.gradient_between`: the covariant derivative.
* `FurtherProofs.Orbifold.QuaternionBundle.isParallelPairing_between`: products with sections and
  forms for the connection `B`.
* `FurtherProofs.Orbifold.QuaternionBundle.curvatureMap_between`: the curvature.
-/

open scoped Manifold Quaternion

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {A B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A) (hB : F.IsConnection B)

include hA hB in
/-- Products with connections from both sides are a form with values in the skew maps. -/
theorem isSkewForm_between :
    F.IsSkewForm fun i x => LinearMap.mulLeft ℝ (A x i) - LinearMap.mulRight ℝ (B x i) :=
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  InstantonKnot.QuaternionBundle.isSkewForm_between (isConnection_comp_proj_iff.2 hA)
    (isConnection_comp_proj_iff.2 hB)

/-- **The homomorphisms from the connection `B` to the connection `A`.** -/
def between : MetricBundle T ℍ[ℝ] := F.toMetricBundle.twist (isSkewForm_between hA hB)

/-- The covariant derivative along a vector of the frame. -/
theorem deriv_between (i : Fin n) (f : X → ℍ[ℝ]) (x : X) :
    (F.between hA hB).deriv i f x = F.defect A B f x i :=
  (MetricBundle.deriv_twist (isSkewForm_between hA hB) i f x).trans (add_sub_assoc _ _ _).symm

/-- **The covariant derivative** is the defect. -/
theorem gradient_between (f : X → ℍ[ℝ]) : (F.between hA hB).gradient f = F.defect A B f :=
  funext fun x => PiLp.ext fun i => deriv_between hA hB i f x

/-- **Products** of homomorphisms with sections and forms for the connection `B`. -/
theorem isParallelPairing_between : IsParallelPairing (F.between hA hB)
    (F.recentre hB.1).toMetricBundle (F.between hA hB) (LinearMap.mul ℝ ℍ[ℝ]) :=
  InstantonKnot.QuaternionBundle.isParallelPairing_between (isConnection_comp_proj_iff.2 hA)
    (isConnection_comp_proj_iff.2 hB)

/-- **The curvature.** -/
theorem curvatureMap_between [I.Boundaryless] (i j : Fin n) (x : X) (p : ℍ[ℝ]) :
    (F.between hA hB).curvatureMap i j x p = F.curvature A i j x * p - p * F.curvature B i j x :=
  InstantonKnot.QuaternionBundle.curvatureMap_between (isConnection_comp_proj_iff.2 hA)
    (isConnection_comp_proj_iff.2 hB) i j (lift x) p

end FurtherProofs.Orbifold.QuaternionBundle
