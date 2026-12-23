import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.CondensationDim.AlgebraDim

/-!
# The twist of an object of order two

Let `b` be an object of a braided category with duals and `μ : b ⊗ b ≅ 𝟙`. The endomorphisms of
`b ⊗ b` are then given by endomorphisms of the unit object, and the dimension of `b` for a twist `θ`
is computed from the twist and the braiding of `b` with itself.

## Main results

* `Published.TensorCat.braiding_self_eq_id_iff`: if `b` has dimension `1`, then the braiding of `b`
  with itself is the identity exactly when the twist of `b` is.
-/

universe v u

namespace Published.TensorCat

open CategoryTheory MonoidalCategory BraidedCategory _root_.TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The action of an endomorphism of the unit object on an object. -/
def unitAct (s : 𝟙_ C ⟶ 𝟙_ C) (X : C) : X ⟶ X := (λ_ X).inv ≫ s ▷ X ≫ (λ_ X).hom

/-- The action of the endomorphisms of the unit object is natural. -/
@[reassoc]
theorem unitAct_naturality (s : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    f ≫ unitAct s Y = unitAct s X ≫ f := by
  simp only [unitAct, Category.assoc, ← leftUnitor_naturality]
  rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

/-- An endomorphism of the unit object acts on the unit object by itself. -/
theorem unitAct_unit (s : 𝟙_ C ⟶ 𝟙_ C) : unitAct s (𝟙_ C) = s := by
  rw [unitAct, unitors_equal, rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]

/-- The action of a composite is the composite of the actions. -/
theorem unitAct_comp (s t : 𝟙_ C ⟶ 𝟙_ C) (X : C) : unitAct (s ≫ t) X = unitAct s X ≫ unitAct t X := by
  simp [unitAct]

/-- The action on the first factor of a tensor product is the action on the product. -/
theorem unitAct_whiskerRight (s : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) : unitAct s X ▷ Y = unitAct s (X ⊗ Y) := by
  simp only [unitAct]
  monoidal

/-- In a braided category the action on the second factor of a tensor product is the action on the
product. -/
theorem whiskerLeft_unitAct [BraidedCategory C] (s : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) :
    X ◁ unitAct s Y = unitAct s (X ⊗ Y) := by
  rw [← cancel_mono (β_ X Y).hom, braiding_naturality_right, unitAct_whiskerRight,
    unitAct_naturality]

/-- If `X` is isomorphic to the unit object, its endomorphisms are given by those of the unit
object. -/
theorem eq_unitAct {X : C} (μ : X ≅ 𝟙_ C) (f : X ⟶ X) : f = unitAct (μ.inv ≫ f ≫ μ.hom) X := by
  rw [← cancel_mono μ.hom, ← unitAct_naturality, unitAct_unit, Iso.hom_inv_id_assoc]

/-- If `X` is isomorphic to the unit object, only the identity of the unit object acts trivially on
`X`. -/
theorem unitAct_eq_id_iff {X : C} (μ : X ≅ 𝟙_ C) {s : 𝟙_ C ⟶ 𝟙_ C} :
    unitAct s X = 𝟙 X ↔ s = 𝟙 (𝟙_ C) := by
  rw [← cancel_mono μ.hom, ← unitAct_naturality, unitAct_unit, Category.id_comp, ← cancel_epi μ.hom,
    Category.comp_id]

/-- Tensoring with an object of order two is faithful. -/
theorem whiskerRight_injective {b X Y : C} (μ : b ⊗ b ≅ 𝟙_ C) :
    Function.Injective fun f : X ⟶ Y ↦ f ▷ b := by
  have h (f : X ⟶ Y) : f = (ρ_ X).inv ≫ X ◁ μ.inv ≫ (α_ X b b).inv ≫ f ▷ b ▷ b ≫ (α_ Y b b).hom ≫
      Y ◁ μ.hom ≫ (ρ_ Y).hom := by
    rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp
  intro f g hfg
  rw [h f, h g]
  simp only at hfg
  rw [hfg]

variable [BraidedCategory C]

/-- The zigzag identity for an object `b` with an isomorphism `μ : b ⊗ b ≅ 𝟙`: the inverse of `μ`
and the product of `μ` with the square of the braiding of `b` with itself. -/
theorem zigzag_of_iso {b : C} (μ : b ⊗ b ≅ 𝟙_ C) (s : 𝟙_ C ⟶ 𝟙_ C)
    (hs : (β_ b b).hom = unitAct s (b ⊗ b)) :
    μ.inv ▷ b ≫ (α_ b b b).hom ≫ b ◁ (μ.hom ≫ s ≫ s) = (λ_ b).hom ≫ (ρ_ b).inv := by
  have hβ : (β_ (b ⊗ b) b).hom = (α_ b b b).hom ≫ unitAct (s ≫ s) _ := by
    have h : (β_ (b ⊗ b) b).hom = (α_ b b b).hom ≫ unitAct s _ ≫ (α_ b b b).inv ≫ unitAct s _ ≫
        (α_ b b b).hom := by
      rw [← whiskerLeft_unitAct s b (b ⊗ b), ← unitAct_whiskerRight s (b ⊗ b) b, ← hs,
        ← cancel_epi (α_ b b b).inv, ← cancel_mono (α_ b b b).inv]
      simp
    rw [h, unitAct_comp, ← unitAct_naturality s (α_ b b b).hom, Iso.inv_hom_id_assoc]
  calc μ.inv ▷ b ≫ (α_ b b b).hom ≫ b ◁ (μ.hom ≫ s ≫ s)
      = μ.inv ▷ b ≫ ((α_ b b b).hom ≫ unitAct (s ≫ s) _) ≫ b ◁ μ.hom := by
        rw [MonoidalCategory.whiskerLeft_comp, ← unitAct_unit (s ≫ s), whiskerLeft_unitAct,
          unitAct_naturality, Category.assoc, unitAct_unit]
    _ = μ.inv ▷ b ≫ μ.hom ▷ b ≫ (β_ (𝟙_ C) b).hom := by
        rw [← hβ, braiding_naturality_left]
    _ = (λ_ b).hom ≫ (ρ_ b).inv := by simp

/-- If `b ⊗ b ≅ 𝟙` and `b` has dimension `1` for the twist `θ`, then the braiding of `b` with itself
is the identity exactly when the twist of `b` is. -/
theorem braiding_self_eq_id_iff [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {b : C}
    (μ : b ⊗ b ≅ 𝟙_ C) (hd : ribbonDim θ b = 𝟙 (𝟙_ C)) :
    (β_ b b).hom = 𝟙 (b ⊗ b) ↔ θ.hom.app b = 𝟙 b := by
  obtain ⟨s, hs⟩ : ∃ s, (β_ b b).hom = unitAct s (b ⊗ b) := ⟨_, eq_unitAct μ _⟩
  obtain ⟨t, ht⟩ : ∃ t, θ.hom.app b = unitAct t b :=
    ⟨_, whiskerRight_injective μ ((eq_unitAct μ _).trans (unitAct_whiskerRight _ _ _).symm)⟩
  have hcube : t ≫ s ≫ s ≫ s = 𝟙 (𝟙_ C) := by
    rw [ribbonDim_eq_of_zigzag θ μ.inv (μ.hom ≫ s ≫ s) (zigzag_of_iso μ s hs), hs, ht] at hd
    dsimp only [Functor.id_obj] at hd
    rwa [unitAct_whiskerRight, ← unitAct_naturality_assoc s μ.hom,
      ← unitAct_naturality_assoc t μ.hom, unitAct_unit, unitAct_unit, Iso.inv_hom_id_assoc] at hd
  have hsq : s ≫ s ≫ t ≫ t = 𝟙 (𝟙_ C) := by
    have h : θ.hom.app (b ⊗ b) = 𝟙 (b ⊗ b) := by
      rw [← cancel_mono μ.hom]
      simpa [IsTwist.app_unit hθ] using (θ.hom.naturality μ.hom).symm
    rw [hθ, hs, ht, MonoidalCategory.tensorHom_def] at h
    dsimp only [Functor.id_obj] at h
    rw [unitAct_whiskerRight, whiskerLeft_unitAct] at h
    rw [← unitAct_eq_id_iff μ]
    simpa only [unitAct_comp] using h
  have ht' : unitAct t b = 𝟙 b ↔ t = 𝟙 (𝟙_ C) := by
    rw [← unitAct_eq_id_iff μ, ← unitAct_whiskerRight]
    exact ⟨fun h ↦ by rw [h, id_whiskerRight],
      fun h ↦ whiskerRight_injective μ (h.trans (id_whiskerRight b b).symm)⟩
  rw [hs, ht, unitAct_eq_id_iff μ]
  refine Iff.trans ⟨?_, ?_⟩ ht'.symm <;> rintro rfl
  · simpa using hcube
  · simp only [Category.comp_id, Category.id_comp] at hcube hsq
    simpa [hsq] using hcube

end Published.TensorCat
