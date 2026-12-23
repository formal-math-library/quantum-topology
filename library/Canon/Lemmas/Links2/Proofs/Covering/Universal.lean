/-
Universal coverings in the proofs and in the official library.
-/
import Canon.Other.Proofs.Manifold.Aspherical
import Canon.Topology.UniversalCover
import Mathlib.Topology.Homotopy.Lifting

/-!
# Universal coverings

`Canon.IsUniversalCover p` of the proofs says that `p` is a covering map onto its base with simply
connected total space.  The official `IsUniversalCovering p e₀ x₀` is about pointed spaces and does
not ask that `p` is onto.  So the first says that `p` is onto and an official universal covering
for some base point `e₀`, and then it is one for every `e₀`, with `x₀` the image of `e₀`.  Over a
path-connected base an official universal covering is always onto.

## Main statements

* `Published2.Links.Covering.isUniversalCover_iff`: for all spaces, with some base point.
* `Published2.Links.Covering.isUniversalCovering_iff`: which base points do.
* `Published2.Links.Covering.isUniversalCover_iff_of_pathConnectedSpace`: over a path-connected
  base.
-/

namespace Published2.Links.Covering

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- A universal covering of the proofs is a map onto `X` that is an official universal covering of
`X` for some base point. -/
theorem isUniversalCover_iff :
    Canon.IsUniversalCover p ↔
      Function.Surjective p ∧ ∃ e₀ x₀, IsUniversalCovering p e₀ x₀ := by
  constructor
  · rintro ⟨hp, hs, hE⟩
    exact ⟨hs, Classical.arbitrary E, _, hp, hE, rfl⟩
  · rintro ⟨hs, e₀, x₀, hp, hE, -⟩
    exact ⟨hp, hs, hE⟩

/-- The points over `x₀` are the base points for which a universal covering of the proofs is an
official one of `(X, x₀)`. -/
theorem isUniversalCovering_iff (h : Canon.IsUniversalCover p) (e₀ : E) (x₀ : X) :
    IsUniversalCovering p e₀ x₀ ↔ p e₀ = x₀ :=
  ⟨fun h' => h'.2.2, fun h' => ⟨h.isCoveringMap, h.simplyConnectedSpace, h'⟩⟩

/-- Over a path-connected space the universal coverings of the proofs are the official ones, for
some base point. -/
theorem isUniversalCover_iff_of_pathConnectedSpace [PathConnectedSpace X] :
    Canon.IsUniversalCover p ↔ ∃ e₀ x₀, IsUniversalCovering p e₀ x₀ := by
  rw [isUniversalCover_iff, and_iff_right_iff_imp]
  rintro ⟨e₀, x₀, hp, hE, rfl⟩ x
  let γ := PathConnectedSpace.somePath (p e₀) x
  exact ⟨hp.liftPath γ e₀ γ.source 1,
    (congrFun (hp.liftPath_lifts γ e₀ γ.source) 1).trans γ.target⟩

end Published2.Links.Covering
