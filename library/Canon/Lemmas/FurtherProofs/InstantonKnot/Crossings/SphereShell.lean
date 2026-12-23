/-
Spheres in 3-manifolds and the tubes that cross them once.
-/
import Canon.Knot.Tube
import Canon.Manifold.Orientation.Euclidean

/-!
# Spheres in 3-manifolds

A sphere in a 3-manifold is given by coordinates about it, a map defined near the unit sphere of
`ℝ³`.  A circle that crosses the sphere once is given by a tube, which near the sphere runs along
the axis through the pole.

## Main definitions

* `InstantonKnot.IsSphereShell o β δ`: the coordinates.
* `InstantonKnot.IsDualTube β T δ ε ρ`: the tube.
-/

open scoped Manifold ContDiff
open Set Knot

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The map `β` is an embedding of the points of `ℝ³` at a distance less than `δ` from the unit
sphere and preserves orientation there. -/
structure IsSphereShell [IsManifold (𝓡 3) ∞ Y] (o : Manifold.Orientation (𝓡 3) Y)
    (β : EuclideanSpace ℝ (Fin 3) → Y) (δ : ℝ) : Prop where
  pos : 0 < δ
  lt_one : δ < 1
  injOn : InjOn β {x | |‖x‖ - 1| < δ}
  isLocalDiffeomorphAt : ∀ x, |‖x‖ - 1| < δ → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ β x
  preservesAt : ∀ x, |‖x‖ - 1| < δ → (Manifold.Orientation.euclidean 3).PreservesAt o β x

/-- The tube `T` crosses the sphere of `β` once, at the pole `(0, 0, 1)`.  For `|t| ≤ ε` it runs in
the coordinates along the third axis, with the width `ρ`. -/
structure IsDualTube (β : EuclideanSpace ℝ (Fin 3) → Y) {K : Link (𝓡 3) Y 1} (T : Tube K)
    (δ ε ρ : ℝ) : Prop where
  pos : 0 < ρ
  lt : 2 * ρ < ε
  le : 2 * ε ≤ δ
  apply_eq : ∀ t w, |t| ≤ ε → ‖w‖ ≤ 2 → T 0 (t, w) = β !₂[ρ * w.re, ρ * w.im, 1 + t]
  notMem : ∀ t w, ε ≤ |t| → |t| ≤ Real.pi → ‖w‖ ≤ 2 → T 0 (t, w) ∉ β '' Metric.sphere 0 1

end FurtherProofs.InstantonKnot

end
