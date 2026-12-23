/-
The monoidal category of Kirby tangles in the cube.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.BesideLaws

/-!
# The monoidal category of Kirby tangles in the cube

Its objects are the rows `E_k` of `k` ends, and its morphisms are the Kirby tangles in the cube, up
to 2-equivalence.  Vertical juxtaposition is the composition, and horizontal juxtaposition is the
tensor product.

## Main definitions

* `Kirby.CubeTangleCat`, with `category` and `monoidalCategory`: the monoidal category.
* `Kirby.CubeTangleCat.homMk`: the morphism that a Kirby tangle in the cube represents.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Kirby

namespace Ends

variable {k₁ k₂ k₃ l₁ l₂ l₃ m₁ m₂ : ℕ}

theorem card_beside_standard (k l : ℕ) :
    ((standard k).beside (standard l)).points.card = (standard (k + l)).points.card := by
  simp only [card_beside, card_standard]

/-- Horizontal juxtaposition, with the standard ends. -/
def besideStandard (f : standard k₁ ⟶ standard l₁) (g : standard k₂ ⟶ standard l₂) :
    standard (k₁ + k₂) ⟶ standard (l₁ + l₂) :=
  spacer (card_beside_standard k₁ k₂).symm ≫ besideHom f g ≫ spacer (card_beside_standard l₁ l₂)

theorem besideStandard_id (k l : ℕ) : besideStandard (𝟙 (standard k)) (𝟙 (standard l)) = 𝟙 _ := by
  rw [besideStandard, besideHom_id, Category.id_comp, spacer_comp_spacer, spacer_self]

theorem besideStandard_comp (f₁ : standard k₁ ⟶ standard l₁) (f₂ : standard k₂ ⟶ standard l₂)
    (g₁ : standard l₁ ⟶ standard m₁) (g₂ : standard l₂ ⟶ standard m₂) :
    besideStandard f₁ f₂ ≫ besideStandard g₁ g₂ = besideStandard (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  simp only [besideStandard, besideHom_comp, Category.assoc, spacer_comp_spacer_assoc, spacer_self,
    Category.id_comp]

theorem besideStandard_assoc (f₁ : standard k₁ ⟶ standard l₁) (f₂ : standard k₂ ⟶ standard l₂)
    (f₃ : standard k₃ ⟶ standard l₃) (h : (standard (l₁ + l₂ + l₃)).points.card =
      (standard (l₁ + (l₂ + l₃))).points.card) (h' : (standard (k₁ + k₂ + k₃)).points.card =
      (standard (k₁ + (k₂ + k₃))).points.card) :
    besideStandard (besideStandard f₁ f₂) f₃ ≫ spacer h =
      spacer h' ≫ besideStandard f₁ (besideStandard f₂ f₃) := by
  simp only [besideStandard, besideHom_spacer_left, besideHom_spacer_right, besideHom_assoc,
    Category.assoc, spacer_comp_spacer_assoc, spacer_comp_spacer]

theorem points_standard_zero : (standard 0).points = ∅ :=
  Finset.card_eq_zero.1 (card_standard 0)

theorem besideStandard_id_left (f : standard k₁ ⟶ standard l₁)
    (h : (standard (0 + l₁)).points.card = (standard l₁).points.card)
    (h' : (standard (0 + k₁)).points.card = (standard k₁).points.card) :
    besideStandard (𝟙 (standard 0)) f ≫ spacer h = spacer h' ≫ f := by
  simp only [besideStandard, besideHom_id_left points_standard_zero, Category.assoc,
    spacer_comp_spacer_assoc, spacer_comp_spacer, spacer_self, Category.comp_id]

theorem besideStandard_id_right (f : standard k₁ ⟶ standard l₁)
    (h : (standard (l₁ + 0)).points.card = (standard l₁).points.card)
    (h' : (standard (k₁ + 0)).points.card = (standard k₁).points.card) :
    besideStandard f (𝟙 (standard 0)) ≫ spacer h = spacer h' ≫ f := by
  simp only [besideStandard, besideHom_id_right points_standard_zero, Category.assoc,
    spacer_comp_spacer_assoc, spacer_comp_spacer, spacer_self, Category.comp_id]

end Ends

/-- The category of Kirby tangles in the cube.  An object is a row of ends, given by its number. -/
structure CubeTangleCat where
  /-- The number of ends. -/
  ends : ℕ

namespace CubeTangleCat

open Ends

/-- The morphisms from `k` to `l` are the Kirby tangles from `E_k` to `E_l` up to 2-equivalence.
They are composed by vertical juxtaposition. -/
instance category : Category CubeTangleCat where
  Hom X Y := standard X.ends ⟶ standard Y.ends
  id X := 𝟙 (standard X.ends)
  comp {X Y Z} f g := (f : standard X.ends ⟶ standard Y.ends) ≫ (g : _ ⟶ standard Z.ends)
  id_comp {X Y} f := Category.id_comp (f : standard X.ends ⟶ standard Y.ends)
  comp_id {X Y} f := Category.comp_id (f : standard X.ends ⟶ standard Y.ends)
  assoc {W X Y Z} f g h := Category.assoc (f : standard W.ends ⟶ standard X.ends)
    (g : _ ⟶ standard Y.ends) (h : _ ⟶ standard Z.ends)

/-- The morphism that a Kirby tangle in the cube represents. -/
def homMk {k l : ℕ} (K : EmbeddedTangle k l) : (⟨k⟩ : CubeTangleCat) ⟶ ⟨l⟩ :=
  classOf K

theorem homMk_eq_iff {k l : ℕ} {K K' : EmbeddedTangle k l} :
    homMk K = homMk K' ↔ K.TwoEquivalent K' :=
  classOf_eq_iff

theorem exists_homMk_eq {k l : ℕ} (f : (⟨k⟩ : CubeTangleCat) ⟶ ⟨l⟩) : ∃ K, homMk K = f :=
  exists_classOf_eq f

/-- Vertical juxtapositions represent the composites. -/
theorem homMk_eq_comp {k l m : ℕ} {K : EmbeddedTangle k l} {K' : EmbeddedTangle l m}
    {K'' : EmbeddedTangle k m} (h : K.IsStack K' K'') : homMk K'' = homMk K ≫ homMk K' :=
  classOf_eq_comp h

theorem eqToHom_eq_spacer {X Y : CubeTangleCat} (h : X = Y) :
    eqToHom h = (spacer (by rw [h]) : standard X.ends ⟶ standard Y.ends) := by
  subst h
  exact (spacer_self _).symm

/-- Numbers of ends add, and Kirby tangles stand side by side. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct CubeTangleCat where
  tensorObj X Y := ⟨X.ends + Y.ends⟩
  tensorHom f g := besideStandard f g
  whiskerLeft X _ _ f := besideStandard (𝟙 (standard X.ends)) f
  whiskerRight f Y := besideStandard f (𝟙 (standard Y.ends))
  tensorUnit := ⟨0⟩
  associator X Y Z := eqToIso (congrArg mk (Nat.add_assoc X.ends Y.ends Z.ends))
  leftUnitor X := eqToIso (congrArg mk (Nat.zero_add X.ends))
  rightUnitor X := eqToIso (congrArg mk (Nat.add_zero X.ends))

theorem eqToHom_tensorHom_id {X Y : CubeTangleCat} (h : X = Y) (Z : CubeTangleCat) :
    (eqToHom h ⊗ₘ 𝟙 Z) = eqToHom (by rw [h]) := by
  subst h
  exact besideStandard_id _ _

theorem id_tensorHom_eqToHom {X Y : CubeTangleCat} (h : X = Y) (Z : CubeTangleCat) :
    (𝟙 Z ⊗ₘ eqToHom h) = eqToHom (by rw [h]) := by
  subst h
  exact besideStandard_id _ _

/-- **Horizontal juxtaposition** is the tensor product. -/
instance monoidalCategory : MonoidalCategory CubeTangleCat :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => besideStandard_id X.ends Y.ends)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => besideStandard_comp f₁ f₂ g₁ g₂)
    (associator_naturality := fun f₁ f₂ f₃ => by
      simp only [MonoidalCategoryStruct.associator, eqToIso.hom, eqToHom_eq_spacer]
      exact besideStandard_assoc f₁ f₂ f₃ _ _)
    (leftUnitor_naturality := fun f => by
      simp only [MonoidalCategoryStruct.leftUnitor, eqToIso.hom, eqToHom_eq_spacer]
      exact besideStandard_id_left f _ _)
    (rightUnitor_naturality := fun f => by
      simp only [MonoidalCategoryStruct.rightUnitor, eqToIso.hom, eqToHom_eq_spacer]
      exact besideStandard_id_right f _ _)
    (pentagon := fun W X Y Z => by
      simp only [MonoidalCategoryStruct.associator, eqToIso.hom]
      rw [eqToHom_tensorHom_id, id_tensorHom_eqToHom]
      simp)
    (triangle := fun X Y => by
      simp only [MonoidalCategoryStruct.associator, MonoidalCategoryStruct.leftUnitor,
        MonoidalCategoryStruct.rightUnitor, eqToIso.hom]
      rw [eqToHom_tensorHom_id, id_tensorHom_eqToHom]
      simp)

/-- Horizontal juxtapositions represent the tensor products. -/
theorem homMk_eq_tensorHom {k l k' l' : ℕ} {K : EmbeddedTangle k l} {K' : EmbeddedTangle k' l'}
    {K'' : EmbeddedTangle (k + k') (l + l')} (h : K.IsBeside K' K'') :
    homMk K'' = (homMk K ⊗ₘ homMk K') :=
  classOf_eq_of_isBeside h (card_beside_standard k k').symm (card_beside_standard l l')

end CubeTangleCat

end Kirby

end
