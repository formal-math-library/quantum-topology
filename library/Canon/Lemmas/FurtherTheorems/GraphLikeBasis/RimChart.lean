/-
Charts of a surface at the rim of a superlevel set.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Rim charts

The part `ρ ≥ 0` of a surface has the rim `ρ = 0`.  A rim chart is an embedded plane in which the
rim is the line `y = 4` and `ρ` grows with `y`.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.IsRimChart ρ X`: the map `X` is a rim chart for the function `ρ`.
* `FurtherTheorems.GraphLikeBasis.punctured q`: the complement of the point `q`.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsRimChart.strictMono`: the function grows along the lines.
-/

open scoped Manifold ContDiff
open Function Set

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- The complement of a point. -/
def punctured {F : Type*} [TopologicalSpace F] [T1Space F] (q : F) : TopologicalSpace.Opens F :=
  ⟨{q}ᶜ, isOpen_compl_singleton⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- The embedded plane `X` is a chart at the rim of the part `ρ ≥ 0` of the surface: the rim is the
line `y = 4`, and `ρ` grows with `y`. -/
structure IsRimChart (ρ : F → ℝ) (X : ℝ × ℝ → F) : Prop where
  /-- The plane is immersed. -/
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ X
  /-- The plane is embedded. -/
  injective : Injective X
  /-- The rim is a line. -/
  eq_zero : ∀ x, ρ (X (x, 4)) = 0
  /-- The function grows along the lines. -/
  deriv_pos : ∀ x y, 0 < deriv (fun y => ρ (X (x, y))) y

namespace IsRimChart

variable {ρ : F → ℝ} {X : ℝ × ℝ → F} (hX : IsRimChart ρ X)
include hX

/-- The function grows strictly along the lines of the chart. -/
theorem strictMono (x : ℝ) : StrictMono fun y => ρ (X (x, y)) :=
  strictMono_of_deriv_pos (hX.deriv_pos x)

/-- The lower half of the chart lies outside the rim. -/
theorem neg_iff {x y : ℝ} : ρ (X (x, y)) < 0 ↔ y < 4 := by
  rw [← hX.eq_zero x]
  exact (hX.strictMono x).lt_iff_lt

/-- The upper half of the chart lies inside the rim. -/
theorem nonneg_iff {x y : ℝ} : 0 ≤ ρ (X (x, y)) ↔ 4 ≤ y := by
  rw [← not_lt, hX.neg_iff, not_lt]

end IsRimChart

end FurtherTheorems.GraphLikeBasis
