import Canon.Lemmas.Homfly.SkeinCategory.Crossings
import Canon.Published2.HomflyPair

/-!
# Dual objects that satisfy the framed HOMFLYPT relations

The proofs about the HOMFLYPT skein category collect the relations between two dual objects in
`Homfly.SkeinData`. They are the official relations `Published2.IsHomflyPair`.

## Main results

* `Published2.Links.Homfly.skeinData_iff`
-/

open CategoryTheory MonoidalCategory

namespace Published2.Links.Homfly

/-- **The hypotheses of the proofs on two dual objects are the official framed HOMFLYPT relations**
with the same parameters. -/
theorem skeinData_iff {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [Preadditive C] {R : Type*} [CommRing R] [Linear R C] {X X' : C} [ExactPairing X X']
    [ExactPairing X' X] {x κ : Rˣ} {z δ : R} :
    Homfly.SkeinData X X' x z δ κ ↔ IsHomflyPair X X' x z κ δ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

end Published2.Links.Homfly
