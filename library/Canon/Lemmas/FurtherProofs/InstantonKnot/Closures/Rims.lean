/-
Surfaces with boundary circles inside oriented surfaces.
-/
import Canon.Manifold.Orientation.LocalSign
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Rims

A surface with boundary circles lies in an oriented surface, and the part of the oriented surface
outside of each circle is parametrised by a half-open band.  The bands tell in which direction the
circles run round the surface.

## Main definition

* `InstantonKnot.HasRims o j e κ`: the bands `κ` lie outside of the circles `e` and keep the
  orientation.
-/

open Set Topology
open scoped Manifold

namespace FurtherProofs.InstantonKnot

variable {n : ℕ} {S T : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] [TopologicalSpace T]

/-- The space `T` lies in the oriented surface `S` by the locally injective map `j`, and outside of
each circle `e i` lies the half-open band `κ i`, which keeps the orientation. -/
structure HasRims (o : Manifold.Orientation (𝓡 2) S) (j : T → S) (e : Fin n → C(Circle, T))
    (κ : Fin n → Circle × ℝ → S) : Prop where
  continuous : Continuous j
  exists_injOn : ∀ y, ∃ U ∈ 𝓝 y, InjOn j U
  continuousOn : ∀ i, ContinuousOn (κ i) {p | 0 ≤ p.2}
  injOn : ∀ i, InjOn (κ i) {p | 0 ≤ p.2}
  apply_zero : ∀ i z, κ i (z, 0) = j (e i z)
  eventually_ne : ∀ i z, ∀ᶠ y in 𝓝 (e i z), ∀ p : Circle × ℝ, 0 < p.2 → κ i p ≠ j y
  hasLocalSign : ∀ i (x : EuclideanSpace ℝ (Fin 2)), 0 < x 1 →
    o.HasLocalSign (fun x => κ i (Circle.exp (x 0), x 1)) x 1

end FurtherProofs.InstantonKnot
