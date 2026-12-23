/-
Universal coverings with their groups are the universal coverings of pointed spaces.
-/
import Canon.Hyperbolic.UniversalCovering
import Canon.Lemmas.Covering.OrbitSpace
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Links3.Covering.DeckGroup
import Canon.Topology.UniversalCover

/-!
# Universal coverings with their groups

A universal covering that is given with its group of covering transformations, as an orbit space, is
the same as a covering map from a simply connected space.

## Main result

* `Hyperbolic.UniversalCovering.exists_proj_comp_eq_iff`
-/

namespace Hyperbolic.UniversalCovering

universe u v

/-- `Hyperbolic.UniversalCovering` is **the universal covering of a pointed space**: over a
path-connected and locally path-connected space `X` its projections are, up to homeomorphisms of the
covering spaces, the covering maps from simply connected spaces with a point over the base point. -/
theorem exists_proj_comp_eq_iff {X : Type u} {E : Type v} [TopologicalSpace X] [TopologicalSpace E]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] {p : E → X} {e₀ : E} {x₀ : X} :
    (∃ (C : UniversalCovering.{u, v} X) (f : E ≃ₜ C.E),
      C.proj ∘ f = p ∧ f e₀ = C.basePoint ∧ C.base = x₀) ↔ IsUniversalCovering p e₀ x₀ := by
  constructor
  · rintro ⟨C, f, rfl, hf, rfl⟩
    have := C.simplyConnectedSpace
    have hC : IsCoveringMap C.proj :=
      (C.isQuotientCoveringMap.homeomorph_comp C.homeomorph.symm).isCoveringMap
    exact ⟨hC.comp_homeomorph f, f.toHomotopyEquiv.simplyConnectedSpace,
      (congrArg C.proj hf).trans (C.homeomorph.symm_apply_eq.2 C.homeomorph_base.symm)⟩
  · rintro ⟨hp, hE, rfl⟩
    have := hp.isLocalHomeomorph.locallyPathConnectedSpace
    have hq : IsQuotientCoveringMap p (deckTransformations p) :=
      Published3.isQuotientCoveringMap_deck ⟨hp, fun e e' h =>
        (hp.exists_homeomorph_of_simplyConnected hp e e' h).imp fun _ h => h⟩
          hp.surjective_of_pathConnectedSpace
    exact ⟨⟨E, deckTransformations p, hq.homeomorphQuotient, hq.quotientMk, hE, p e₀, e₀,
      hq.homeomorphQuotient_apply e₀⟩, Homeomorph.refl E, rfl, rfl, rfl⟩

end Hyperbolic.UniversalCovering
