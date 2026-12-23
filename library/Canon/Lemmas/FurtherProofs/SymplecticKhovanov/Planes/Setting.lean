/-
Submanifolds over planes, and their shift along the diagonals.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.Flattened
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Complete
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.ConfinedStrips
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Planes

/-!
# The shift of a resolution

In the product of a manifold with `N` planes a submanifold lies over the axes of the planes far out,
where it is a product with them.  The lines `x + y = 0` go through the origin of the planes.  A shift
along the diagonals moves the submanifold so that they cross its axes, in `2^N` points, one for each
choice of an axis in each plane.  The almost complex structures on the product may be sheared over
the points of the lines between the axes, which the submanifold does not meet.

## Main definitions

* `SymplecticKhovanov.IsResolved L V`: the submanifold `V` with the parts `L S` over the axes.
* `SymplecticKhovanov.shiftPlanes r`: the shift.
* `SymplecticKhovanov.vertex S`: the common points of the lines and the shifted axes.
* `SymplecticKhovanov.planeShears N ι R`: the region of the shears.
-/

open Set HeegaardFloer FloerAnalysis SeidelSmith
open HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- The common points of the lines `x + y = 0` and the shifted axes. -/
def vertex {N : ℕ} (S : Fin N → Bool) (k : Fin N) : ℂ := diagonalShift 1 (corner 2 S k)

variable {d N : ℕ} {M : Type*}

/-- The shift in all planes at once. -/
def shiftPlanes (r : ℝ) (p : M × (Fin N → ℂ)) : M × (Fin N → ℂ) :=
  (p.1, fun k => diagonalShift r (p.2 k))

/-- The region of the shears: over the ball of radius `R`, where some plane is near the origin. -/
def planeShears {E : Type*} [Norm E] (N : ℕ) (ι : M → E) (R : ℝ) : Set (M × (Fin N → ℂ)) :=
  {p | ‖ι p.1‖ < R ∧ (∃ k, ‖p.2 k‖ < 1 / 2) ∧ ∀ k, ‖p.2 k‖ < 6}

variable [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]

/-- The closed submanifold `V` of the product with `N` planes lies over the axes, except near the
origins.  It is a product with the axes, with the parts `L S`. -/
structure IsResolved (L : (Fin N → Bool) → Set M) (V : Set (M × (Fin N → ℂ))) : Prop where
  isClosed : IsClosed V
  isFlattened : GLUB.IsFlattened (d := d + N) V
  exists_isCompact : ∃ C : Set M, IsCompact C ∧ ∀ p ∈ V, p.1 ∈ C
  mem_cross : ∀ p ∈ V, ∀ k, p.2 k ∈ cross
  update_mem : ∀ p ∈ V, ∀ k, 1 / 2 ≤ ‖p.2 k‖ → ∀ c : ℝ, 1 / 2 ≤ ‖c * p.2 k‖ →
    (p.1, Function.update p.2 k (c * p.2 k)) ∈ V
  mem_corner_iff : ∀ S m, (m, corner 2 S) ∈ V ↔ m ∈ L S
  /-- The tangent spaces split over the planes. -/
  exists_splitting : ∀ k, ∃ P : M × (Fin N → ℂ) → (Fin (d + N) → ℂ) →L[ℝ] (Fin (d + N) → ℂ),
    (∀ x₀, ContDiffOn ℝ ∞ (coefficients (fun _ => P) x₀)
      (PathSpace.chartDomain (Fin (d + N) → ℂ) x₀)) ∧
    ∀ p ∈ V, ∀ v ∈ tangentVectors (d := d + N) V p, P p v ∈ tangentVectors (d := d + N) V p ∧
      ((joinEquiv d N).symm (P p v)).2 = Pi.single k (((joinEquiv d N).symm v).2 k)

end SymplecticKhovanov
