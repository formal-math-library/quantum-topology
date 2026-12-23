import Canon.Other.Proofs.Lemmas.Topology.DeckGroup
import Canon.Topology.Covering.Deck

/-!
# Deck transformations

The subgroup of the homeomorphisms of the total space that the theorems on simply connected
coverings call the deck transformations is the official group of deck transformations, for every
map and with the same action on the total space.

## Main results

* `Published2.Links.Covering.deckTransformations_eq`
* `Published2.Links.Covering.smul_eq_apply`
-/

namespace Published2.Links.Covering

variable {E X : Type*} [TopologicalSpace E]

/-- For every map `p : E → X`, the homeomorphisms `h` of `E` with `p (h e) = p e` for all `e` are
the official deck transformations of `p`, the homeomorphisms `f` with `p ∘ f = p`: the two
subgroups of the homeomorphism group of `E` are equal. -/
theorem deckTransformations_eq (p : E → X) :
    Canon.deckTransformations p = _root_.deckTransformations p := by
  ext h
  exact ⟨fun hh ↦ funext hh, fun hh e ↦ congrFun hh e⟩

/-- A deck transformation acts on the total space as the homeomorphism that it is. -/
theorem smul_eq_apply {p : E → X} (f : _root_.deckTransformations p) (e : E) :
    (⟨f, (deckTransformations_eq p).ge f.2⟩ : Canon.deckTransformations p) • e = (f : E ≃ₜ E) e :=
  rfl

end Published2.Links.Covering
