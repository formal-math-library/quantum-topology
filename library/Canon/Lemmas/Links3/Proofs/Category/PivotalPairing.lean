import Canon.Lemmas.SharedLemmasB.Proofs.Spherical
import Canon.Other.Proofs.Lemmas.Category.Modular.Transparency
import Canon.Published3.TensorCat.PivotalDuality

/-!
# The pairing of an object with its dual on the other side

In a rigid pivotal category `Canon.pivotalPairing` makes an object a dual of its dual.  Its two
morphisms are the official right evaluation and right coevaluation, the pivotal structures being
identified as in `Published3.Links.pivotalCategory_agreement`.

## Main results

* `Published3.Links.pivotalPairing_agreement`: the evaluation and the coevaluation agree.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links

/-- **The pivotal pairing.** For every pivotal structure on a rigid monoidal category, given in
either form, the pairing of `Xᘁ` with `X` has the right evaluation `X ⊗ Xᘁ ⟶ 𝟙` as evaluation and
the right coevaluation `𝟙 ⟶ Xᘁ ⊗ X` as coevaluation. -/
theorem pivotalPairing_agreement {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [P : PivotalCategoryB C] (X : C) :
    letI : Canon.PivotalCategory C := SharedLemmasB.Spherical.pivotalEquiv C P
    (Canon.pivotalPairing X).evaluation' = rightEvaluation X ∧
      (Canon.pivotalPairing X).coevaluation' = rightCoevaluation X :=
  ⟨rfl, rfl⟩

end Published3.Links
