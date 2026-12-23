import Canon.Lemmas.TensorCat.GCrossed.Nondegenerate.Criterion
import Canon.TensorCat.Gauging.TrivialComponent

/-!
# The braiding of the trivial component of a braided `G`-crossed category

The component of degree `1` of a braided `G`-crossed category has an official braiding.  The proofs
take any braiding of this component and ask that it be the crossed braiding followed by the unit
isomorphism of the action.  This file proves that only the official braiding has this property.
-/

open CategoryTheory TensorCat

namespace Published2.Links.GCrossed

universe w w' v u

/-- **The braiding of the trivial component.**  For every braided `G`-crossed category `S`, a
braiding `b` of the component of degree `1` satisfies the rule of the proofs exactly when it is the
official braiding `trivialComponentBraided`. -/
theorem componentBraidingRule_iff {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)
    (b : BraidedCategory (S.grading.component 1).FullSubcategory) :
    S.ComponentBraidingRule ↔ b = S.trivialComponentBraided := by
  refine ⟨fun h => ?_, fun h X Y => by rw [h]; rfl⟩
  obtain ⟨β⟩ := b
  obtain rfl : β = fun X Y =>
      (S.grading.component 1).isoMk (S.trivialBraiding X.obj X.property Y.obj) :=
    funext fun X => funext fun Y => Iso.ext (ObjectProperty.hom_ext _ (h X Y))
  rfl

end Published2.Links.GCrossed
