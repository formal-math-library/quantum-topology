/-
1-handles attached to a 4-manifold with boundary, without corners.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Body

/-!
# Attaching a 1-handle

A 1-handle is attached to a 4-manifold with boundary along two half-balls, as it is attached to the
half-space behind a region in `Body.lean`.

## Main definitions

* `FurtherNotions.RelativeHandlebody.IsOneHandleAttachment`: the manifold `B'` arises from `B` by
  attaching a 1-handle.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
  {B' : Type*} [TopologicalSpace B'] [ChartedSpace (EuclideanHalfSpace 4) B']

/-- The half-balls of radius `1 / 2` in the feet of a 1-handle. -/
def footCores (β : Bool → EuclideanHalfSpace 4 → B) : Set B :=
  {x | ∃ b v, ‖v.1‖ ≤ 1 / 2 ∧ β b v = x}

/-- The 4-manifold `B'` arises from `B` by attaching a 1-handle along the half-balls of radius `2`
given by `β`: the half-balls of radius `1 / 2` are removed and the half-shells round them are
identified by the inversion. -/
structure IsOneHandleAttachment (β : Bool → EuclideanHalfSpace 4 → B) (g : B → B') : Prop where
  foot_isLocalDiffeomorphAt : ∀ b v, ‖v.1‖ ≤ 2 → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (β b) v
  foot_injective : ∀ b c v w, ‖v.1‖ ≤ 2 → ‖w.1‖ ≤ 2 → β b v = β c w → b = c ∧ v = w
  isLocalDiffeomorphAt : ∀ x ∉ footCores β, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g x
  eq_iff : ∀ x ∉ footCores β, ∀ y ∉ footCores β, g x = g y ↔
    x = y ∨ ∃ b, ∃ v ∈ halfShell, x = β b v ∧ y = β (!b) (halfInvert v)
  exists_eq : ∀ y, ∃ x ∉ footCores β, g x = y

end FurtherNotions.RelativeHandlebody

end
