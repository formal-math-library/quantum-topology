/-
The curvature of connections on a cylinder over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Curvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderForms

/-!
# Curvature on a cylinder over an orbifold

A connection on the cylinder over a Riemannian orbifold is a path of functions and connections on
the slice.  Its curvature in the directions of the slice is that of the connections, and in the
direction of the line it is the derivative of the path, up to a covariant derivative.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.curvature_cylinder_zero`,
  `FurtherProofs.Orbifold.QuaternionBundle.curvature_cylinder_succ`: the curvature.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {p : ℝ × X}

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (F : MetricBundle T V)

/-- The curvature in the direction of the line vanishes. -/
theorem curvatureMap_cylinder_zero (j : Fin n) : F.cylinder.curvatureMap 0 j.succ p = 0 :=
  F.cover.curvatureMap_cylinder_zero j

/-- The curvature in the directions of the slices. -/
theorem curvatureMap_cylinder_succ (i j : Fin n) :
    F.cylinder.curvatureMap i.succ j.succ p = F.curvatureMap i j p.2 :=
  F.cover.curvatureMap_cylinder_succ i j

end MetricBundle

namespace QuaternionBundle

variable {F : QuaternionBundle T} {A : ℝ × X → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]}
  (hA : F.cylinder.forms.IsDiffAt A p)
include hA

/-- **The curvature in the direction of the line.** -/
theorem curvature_cylinder_zero (j : Fin n) : F.cylinder.curvature A 0 j.succ p =
    _root_.deriv (fun t => A (t, p.2) j.succ) p.1 - F.deriv j (fun y => A (p.1, y) 0) p.2 +
      ⁅A p 0, A p j.succ⁆ :=
  (InstantonKnot.QuaternionBundle.curvature_cylinder_zero (F := F.onCover) hA.lift j).trans
    (congrArg (fun x => _root_.deriv (fun t => A (t, x) j.succ) p.1 - _ +
      ⁅A (p.1, x) 0, A (p.1, x) j.succ⁆) (proj_lift p.2))

/-- **The curvature in the directions of the slices.** -/
theorem curvature_cylinder_succ (i j : Fin n) : F.cylinder.curvature A i.succ j.succ p =
    F.curvature (fun y => toLp 2 fun j => A (p.1, y) j.succ) i j p.2 :=
  InstantonKnot.QuaternionBundle.curvature_cylinder_succ (F := F.onCover) hA.lift i j

end QuaternionBundle

end FurtherProofs.Orbifold
