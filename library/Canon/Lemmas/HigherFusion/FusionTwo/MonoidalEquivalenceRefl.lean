/-
Monoidal equivalence of linear 2-categories is reflexive.
-/
import Canon.HigherFusion.FusionTwo.Equivalence
import Canon.Lemmas.Bicategory.IdentityHomomorphism
import Canon.Lemmas.Bicategory.IdentityHomomorphismHTA2
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.Bicategory.Whitehead

/-!
# Reflexivity of monoidal equivalence

* `HigherFusion.isLinearBiequivalence_refl`: the identity of a linear 2-category is an equivalence.
* `HigherFusion.areMonoidallyEquivalent_refl`: a linear monoidal 2-category is monoidally
  equivalent to itself by the identity homomorphism.
-/

universe w w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion

variable (k : Type w) [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

/-- The identity of a linear 2-category is an equivalence. -/
theorem isLinearBiequivalence_refl : IsLinearBiequivalence k (Pseudofunctor.id B) := by
  refine ⟨⟨fun _ _ ↦ { map_add := rfl }, fun _ _ ↦ { map_smul := fun _ _ ↦ rfl }⟩,
    Pseudofunctor.id B, ?_⟩
  have h : (Pseudofunctor.id B).comp (Pseudofunctor.id B) = Pseudofunctor.id B := by
    apply Bicat.pseudofunctor_ext <;> first
      | rfl
      | (apply heq_of_eq; ext; exact Category.comp_id _)
  rw [h]
  exact ⟨⟨𝟙 _, 𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩, ⟨𝟙 _, 𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩⟩

/-- A linear monoidal 2-category is monoidally equivalent to itself. -/
theorem areMonoidallyEquivalent_refl (MB : MonoidalBicategory B) :
    AreMonoidallyEquivalent k MB MB :=
  ⟨MonoidalHomomorphism.ofData (SymBicatId.monoidalId MB.tensorUnit)
    (SymBicatId.monoidalId_hta1 MB) (SymBicatId.monoidalId_hta2 MB), isLinearBiequivalence_refl k⟩

end HigherFusion
