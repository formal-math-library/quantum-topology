/-
Closed balls of Euclidean space lifted to a space that is immersed in it.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Lifted balls

A three-manifold `M` with a local homeomorphism `δ : M → ℝ³` contains copies of those closed balls
of `ℝ³` over which `δ` has a section.  Finitely many of them form a domain of `M`; which of them
meet measures how far `M` folds back over itself.

## Main definitions

* `Manifold3.IsBallLift δ v r σ`: sections `σ a` of `δ` over the closed balls of radius `r`.
* `Manifold3.liftedUnion v r σ`: the union of the lifted balls.
* `Manifold3.overlaps v r σ`: the pairs of lifted balls that meet.
* `Manifold3.HasArguments X`: every map from `X` to the circle has a continuous argument.
-/

open Set Metric

namespace Manifold3

/-- Every map from the space to the circle has a continuous argument. -/
def HasArguments (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ u : C(X, Circle), ∃ g : C(X, ℝ), ∀ x, Circle.exp (g x) = u x

variable {M ι : Type*} {v : ι → EuclideanSpace ℝ (Fin 3)} {r s : ℝ}
  {σ : ι → EuclideanSpace ℝ (Fin 3) → M}

/-- The maps `σ a` are continuous sections of `δ` over the closed balls of radius `r` around the
points `v a`. -/
structure IsBallLift [TopologicalSpace M] (δ : M → EuclideanSpace ℝ (Fin 3))
    (v : ι → EuclideanSpace ℝ (Fin 3)) (r : ℝ) (σ : ι → EuclideanSpace ℝ (Fin 3) → M) : Prop where
  continuousOn (a : ι) : ContinuousOn (σ a) (closedBall (v a) r)
  apply_eq (a : ι) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ closedBall (v a) r) : δ (σ a y) = y

/-- The union of the lifted balls of radius `r`. -/
def liftedUnion (v : ι → EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (σ : ι → EuclideanSpace ℝ (Fin 3) → M) : Set M :=
  ⋃ a, σ a '' closedBall (v a) r

/-- The pairs of lifted balls of radius `r` that meet. -/
def overlaps (v : ι → EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (σ : ι → EuclideanSpace ℝ (Fin 3) → M) : Set (ι × ι) :=
  {p | ∃ y ∈ closedBall (v p.1) r ∩ closedBall (v p.2) r, σ p.1 y = σ p.2 y}

/-- The sections may be restricted to smaller balls. -/
theorem IsBallLift.mono [TopologicalSpace M] {δ : M → EuclideanSpace ℝ (Fin 3)}
    (h : IsBallLift δ v r σ) (hsr : s ≤ r) : IsBallLift δ v s σ where
  continuousOn a := (h.continuousOn a).mono (closedBall_subset_closedBall hsr)
  apply_eq a _ hy := h.apply_eq a (closedBall_subset_closedBall hsr hy)

/-- A point of a lifted ball lies in the union. -/
theorem apply_mem_liftedUnion (a : ι) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ closedBall (v a) r) : σ a y ∈ liftedUnion v r σ :=
  mem_iUnion.2 ⟨a, mem_image_of_mem _ hy⟩

/-- Smaller balls overlap less. -/
theorem overlaps_mono (hsr : s ≤ r) : overlaps v s σ ⊆ overlaps v r σ := fun _ ⟨y, hy, h⟩ =>
  ⟨y, ⟨closedBall_subset_closedBall hsr hy.1, closedBall_subset_closedBall hsr hy.2⟩, h⟩

end Manifold3
