import Canon.HigherFusion.FusionTwo.EndUnit
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Inverse equivalences in a bicategory

The right adjoint of a 1-morphism of a bicategory is unique up to exactly one isomorphism that
respects the units, and so is the inverse of an equivalence.  It follows that the associator and
the unitors of composition of linear module 2-functors do not depend on the inverse equivalences
that are chosen for them.

## Main results

* `CategoryTheory.Bicategory.Adjunction.existsUnique_right_iso`: right adjoints are unique.
* `CategoryTheory.Bicategory.Equivalence.existsUnique_inv_iso`: inverse equivalences are unique.
* `HigherFusion.LinearModuleEnd.existsUnique_associator_inv_iso`,
  `HigherFusion.LinearModuleEnd.existsUnique_leftUnitor_inv_iso`,
  `HigherFusion.LinearModuleEnd.existsUnique_rightUnitor_inv_iso`: the inverses of the associator
  and of the unitors.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b : B}

/-- If the left adjoints of two adjunctions are isomorphic, then exactly one isomorphism of the
right adjoints carries the unit of the first to that of the second. -/
theorem Adjunction.existsUnique_right_iso {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj₁ : l₁ ⊣ r₁)
    (adj₂ : l₂ ⊣ r₂) (i : l₁ ≅ l₂) :
    ∃! φ : r₁ ≅ r₂, adj₁.unit ≫ i.hom ▷ r₁ ≫ l₂ ◁ φ.hom = adj₂.unit := by
  refine ⟨conjugateIsoEquiv adj₁ adj₂ i.symm, ?_, fun φ h => ?_⟩
  · beta_reduce
    rw [conjugateIsoEquiv_apply_hom, conjugateEquiv_apply']
    calc
      _ = 𝟙 _ ⊗≫ adj₁.unit ▷ 𝟙 a ⊗≫ (i.hom ▷ (r₁ ≫ 𝟙 a) ≫ l₂ ◁ r₁ ◁ (adj₂.unit ≫ i.inv ▷ r₂)) ⊗≫
          l₂ ◁ adj₁.counit ▷ r₂ ⊗≫ 𝟙 _ := by
        simp only [Iso.symm_hom]
        bicategory
      _ = 𝟙 _ ⊗≫ (adj₁.unit ▷ 𝟙 a ≫ (l₁ ≫ r₁) ◁ (adj₂.unit ≫ i.inv ▷ r₂)) ⊗≫
          (i.hom ▷ (r₁ ≫ l₁) ≫ l₂ ◁ adj₁.counit) ▷ r₂ ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
      _ = 𝟙 _ ⊗≫ (adj₂.unit ≫ i.inv ▷ r₂) ⊗≫
          leftZigzag adj₁.unit adj₁.counit ▷ r₂ ⊗≫ i.hom ▷ r₂ ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, ← whisker_exchange]
        bicategory
      _ = adj₂.unit ⊗≫ (i.inv ≫ i.hom) ▷ r₂ ⊗≫ 𝟙 _ := by
        rw [adj₁.left_triangle]
        bicategory
      _ = adj₂.unit := by
        rw [Iso.inv_hom_id]
        bicategory
  · rw [← Equiv.symm_apply_eq]
    refine Iso.ext ?_
    rw [conjugateIsoEquiv_symm_apply_hom, conjugateEquiv_symm_apply', Iso.symm_hom]
    calc
      _ = 𝟙 _ ⊗≫ (adj₁.unit ≫ i.hom ▷ r₁ ≫ i.inv ▷ r₁ ≫ l₁ ◁ φ.hom) ▷ l₂ ⊗≫
          l₁ ◁ adj₂.counit ⊗≫ 𝟙 _ := by
        rw [hom_inv_whiskerRight_assoc]
        bicategory
      _ = 𝟙 _ ⊗≫ (adj₁.unit ≫ i.hom ▷ r₁ ≫ l₂ ◁ φ.hom) ▷ l₂ ⊗≫
          (i.inv ▷ (r₂ ≫ l₂) ≫ l₁ ◁ adj₂.counit) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange i.inv φ.hom]
        bicategory
      _ = 𝟙 _ ⊗≫ leftZigzag adj₂.unit adj₂.counit ⊗≫ i.inv ⊗≫ 𝟙 _ := by
        rw [h, ← whisker_exchange]
        bicategory
      _ = i.inv := by
        rw [adj₂.left_triangle]
        bicategory

/-- If the 1-morphisms of two adjoint equivalences are isomorphic, then exactly one isomorphism of
the inverses carries the unit of the first to that of the second. -/
theorem Equivalence.existsUnique_inv_iso (e₁ e₂ : a ≌ b) (i : e₁.hom ≅ e₂.hom) :
    ∃! φ : e₁.inv ≅ e₂.inv, e₁.unit.hom ≫ i.hom ▷ e₁.inv ≫ e₂.hom ◁ φ.hom = e₂.unit.hom :=
  Adjunction.existsUnique_right_iso
    ⟨e₁.unit.hom, e₁.counit.hom, e₁.left_triangle_hom, e₁.right_triangle_hom⟩
    ⟨e₂.unit.hom, e₂.counit.hom, e₂.left_triangle_hom, e₂.right_triangle_hom⟩ i

end CategoryTheory.Bicategory

namespace HigherFusion.LinearModuleEnd

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The inverse of the associator of composition is unique: every adjoint equivalence with the same
1-morphism has an inverse that is isomorphic to it, by exactly one isomorphism that respects the
units. -/
theorem existsUnique_associator_inv_iso
    (e : tensorLeftAssoc (tensor k A) ≌ tensorRightAssoc (tensor k A))
    (i : (tensorAssociator k A).associator.hom ≅ e.hom) :
    ∃! φ : (tensorAssociator k A).associator.inv ≅ e.inv,
      (tensorAssociator k A).associator.unit.hom ≫
        i.hom ▷ (tensorAssociator k A).associator.inv ≫ e.hom ◁ φ.hom = e.unit.hom :=
  Equivalence.existsUnique_inv_iso _ e i

/-- The inverse of the left unitor of composition is unique. -/
theorem existsUnique_leftUnitor_inv_iso
    (e : (Bicategory.Prod.sectR (unit k A) _).toPseudofunctor.comp (tensor k A) ≌
      Pseudofunctor.id _)
    (i : (tensorUnit k A).leftUnitor.hom ≅ e.hom) :
    ∃! φ : (tensorUnit k A).leftUnitor.inv ≅ e.inv,
      (tensorUnit k A).leftUnitor.unit.hom ≫
        i.hom ▷ (tensorUnit k A).leftUnitor.inv ≫ e.hom ◁ φ.hom = e.unit.hom :=
  Equivalence.existsUnique_inv_iso _ e i

/-- The inverse of the right unitor of composition is unique. -/
theorem existsUnique_rightUnitor_inv_iso
    (e : (Bicategory.Prod.sectL _ (unit k A)).toPseudofunctor.comp (tensor k A) ≌
      Pseudofunctor.id _)
    (i : (tensorUnit k A).rightUnitor.hom ≅ e.hom) :
    ∃! φ : (tensorUnit k A).rightUnitor.inv ≅ e.inv,
      (tensorUnit k A).rightUnitor.unit.hom ≫
        i.hom ▷ (tensorUnit k A).rightUnitor.inv ≫ e.hom ◁ φ.hom = e.unit.hom :=
  Equivalence.existsUnique_inv_iso _ e i

end HigherFusion.LinearModuleEnd
