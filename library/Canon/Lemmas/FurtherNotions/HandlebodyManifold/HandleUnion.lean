/-
2-handles glued to a 4-manifold along solid tori in its boundary.
-/
import Canon.Kirby.Dotted
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Attachment

/-!
# Handles glued along solid tori

The usual picture of 2-handles: a 4-manifold is the union of a 4-manifold `B` and of handles
`D² × D²`, glued along solid tori `S¹ × D²` in the boundary of `B`, with rounded corners.

## Main definitions

* `FurtherNotions.RelativeHandlebody.floorPoint`: the plane as the boundary of the half-space.
* `FurtherNotions.RelativeHandlebody.cornerTori`: the tori where corners are rounded.
* `FurtherNotions.RelativeHandlebody.IsHandleUnion`: the union of `B` and the handles.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] {n : ℕ}

/-- The handle `D² × D²`. -/
def bidisc : Set (ℂ × ℂ) :=
  closedBall 0 1 ×ˢ closedBall 0 1

/-- The tori `S¹ × ∂D²` in the boundary, where the corners are. -/
def cornerTori (T : Fin n → Circle × EuclideanHalfSpace 3 → B) : Set B :=
  {x | ∃ i u y, y.1 0 = 0 ∧ ‖y.1‖ = 1 ∧ T i (u, y) = x}

/-- The point `b` of the plane as a point of the boundary of the half-space. -/
def floorPoint (b : ℂ) : EuclideanHalfSpace 3 :=
  ⟨!₂[0, b.re, b.im], le_rfl⟩

/-- The 4-manifold `X` is the union of `B` and of handles `D² × D²`, which are glued along the tubes
`S¹ × D²` in the boundary of `B` given by `T`; the corners at the tori `S¹ × ∂D²` are rounded. -/
structure IsHandleUnion (T : Fin n → Circle × EuclideanHalfSpace 3 → B) (g : B → X)
    (η : Fin n → ℂ × ℂ → X) : Prop where
  isClosedEmbedding : IsClosedEmbedding g
  continuousOn : ∀ i, ContinuousOn (η i) bidisc
  handle_injective : ∀ i j, ∀ p ∈ bidisc, ∀ q ∈ bidisc, η i p = η j q → i = j ∧ p = q
  eq_iff : ∀ x i, ∀ q ∈ bidisc,
    g x = η i q ↔ ∃ u : Circle, (u : ℂ) = q.1 ∧ T i (u, floorPoint q.2) = x
  union_eq : range g ∪ ⋃ i, η i '' bidisc = univ
  contMDiffAt : ∀ x ∉ cornerTori T, ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ g x
  bijective_mfderiv : ∀ x ∉ cornerTori T, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) g x)
  handle_isLocalDiffeomorphWithinAt : ∀ i, ∀ q ∈ bidisc, ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1) →
    Kirby.IsLocalDiffeomorphWithinAt (𝓡∂ 4) (η i) bidisc q

end FurtherNotions.RelativeHandlebody

end
