/-
Internal duals in a finite semisimple monoidal 2-category.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Grouplike
import Canon.Lemmas.HigherFusion.FusionTwo.Representing

/-!
# Internal duals

In a finite semisimple linear monoidal 2-category every object `X` has an internal dual: an object
`R` with a 1-morphism `ev : X ⊗ R ⟶ I` such that `g ↦ (1 ⊗ g) ≫ ev` is bijective on isomorphism
classes from 1-morphisms `Y ⟶ R` to 1-morphisms `X ⊗ Y ⟶ I`, for every `Y`.

* `HigherFusion.tensorLeftPseudofunctor M X`: tensoring with an object on the left.
* `HigherFusion.exists_internalDual`: the statement.
-/

universe w w' v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace HigherFusion

variable {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w}
  [Field k] [∀ a b : B, Linear k (a ⟶ b)] {M : MonoidalBicategory B}

variable (M) in
/-- Tensoring with an object on the left, as a pseudofunctor. -/
abbrev tensorLeftPseudofunctor (X : B) : B ⥤ᵖ B :=
  (Bicategory.Prod.sectR X B).toPseudofunctor.comp M.tensor

/-- Tensoring with an object is linear on 2-morphisms. -/
theorem tensorLeftPseudofunctor_locallyLinear (hM : M.IsLinear k) (X : B) :
    (tensorLeftPseudofunctor M X).LocallyLinear k := by
  have hadd {a b : B} {f g : a ⟶ b} (θ θ' : f ⟶ g) :
      M.tensorHom₂ (𝟙 (𝟙 X)) (θ + θ') = M.tensorHom₂ (𝟙 (𝟙 X)) θ + M.tensorHom₂ (𝟙 (𝟙 X)) θ' := by
    have h := hM.map₂_add_smul_right (𝟙 (𝟙 X)) θ θ' 1
    rwa [one_smul, one_smul] at h
  refine ⟨hadd, fun {a b f g} r θ => ?_⟩
  have h := hM.map₂_add_smul_right (𝟙 (𝟙 X)) (0 : f ⟶ g) θ r
  have h0 : M.tensorHom₂ (𝟙 (𝟙 X)) (0 : f ⟶ g) = 0 := by simpa using hadd (0 : f ⟶ g) 0
  rwa [zero_add, h0, zero_add] at h

variable [LocallyLinear k B] [IsAlgClosed k] [CharZero k] (hM : M.IsLinear k)
  (hB : IsFiniteSemisimpleTwoCategory B k) (X : B)

include hM hB

/-- **Every object has an internal dual.** -/
theorem exists_internalDual : ∃ (R : B) (ev : M.tensorObj X R ⟶ M.tensorUnit.unit),
    (∀ (Y : B) (h : M.tensorObj X Y ⟶ M.tensorUnit.unit),
      ∃ g : Y ⟶ R, Nonempty (M.tensorHom (𝟙 X) g ≫ ev ≅ h)) ∧
      ∀ (Y : B) (g g' : Y ⟶ R),
        Nonempty (M.tensorHom (𝟙 X) g ≫ ev ≅ M.tensorHom (𝟙 X) g' ≫ ev) → Nonempty (g ≅ g') :=
  exists_representing hB _ (tensorLeftPseudofunctor_locallyLinear hM X) M.tensorUnit.unit

end HigherFusion
