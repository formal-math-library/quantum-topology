import Canon.Lemmas.SharedLemmasB.Proofs.Spherical

/-!
# Pivotal structures

Some proofs use the pivotal structures `Canon.PivotalCategory`. On a right rigid monoidal category
they are the same data as the official pivotal structures `CategoryTheory.PivotalCategoryB`: the
isomorphisms `X ≅ Xᘁᘁ` are kept.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Pivotal structures.** On every right rigid monoidal category the official pivotal structures
and those of `Canon.PivotalCategory` correspond one to one, and corresponding structures have the
same isomorphism `X ≅ Xᘁᘁ` at every object `X`. -/
theorem pivotalCategory_agreement :
    ∃ e : PivotalCategoryB C ≃ Canon.PivotalCategory C,
      ∀ (P : PivotalCategoryB C) (X : C), (e P).pivotalIso X = P.pivotalIso X :=
  ⟨SharedLemmasB.Spherical.pivotalEquiv C, fun _ _ => rfl⟩

end Published3.Links
