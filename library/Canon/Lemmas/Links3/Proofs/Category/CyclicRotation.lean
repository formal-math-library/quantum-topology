import Canon.Bridge.Proofs.TensorCat.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Pivotal.RotationList
import Canon.TensorCat.CyclicIso

/-!
# Rotation of the tensor product of a list of objects

In a pivotal category some proofs rotate a morphism from the unit object to the tensor product of a
list of objects with `Canon.rotateBlock`: for a concatenation `l ++ m` the factors of `l` are
carried around to the end. For a list `m` with a single entry this is the official cyclic
isomorphism `TensorCat.cyclicIso`, which carries the last factor around to the front, and for a
list `l` with a single entry it is the inverse. The rotation of a longer block is the composite of
the rotations of its entries, by `Canon.rotateBlock_append`.

The proofs' objects are the members `F a` of a family, for the entries `a` of a list. The official
ones are the entries of a list themselves. The products of the two are identified by the identity
of each factor.

## Main results

* `Published3.Links.CyclicRotation.rotateHom_eq_rotateLast`: the rotation of a product of two
  objects.
* `Published3.Links.CyclicRotation.rotateBlock_singleton_eq_cyclicIso`: a single factor that moves
  to the front.
* `Published3.Links.CyclicRotation.rotateBlock_eq_cyclicIso_symm`: a single factor that moves to the
  end.
-/

open CategoryTheory MonoidalCategory ExactPairing Autonomous

namespace Published3.Links.CyclicRotation

universe w x v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Products

variable {α : Type w} (F : α → C)

/-- The product of the members `F a` for the entries `a` of a list is the product of the list of
these objects, by the identity of each factor. -/
def listIso : ∀ l : List α, Canon.tensorList F l ≅ listObj id (l.map F)
  | [] => Iso.refl _
  | a :: l => whiskerLeftIso (F a) (listIso l)

/-- The product for a concatenation of two lists is the product of the concatenation of the lists of
objects, by the identity of each factor. -/
def joinIso : ∀ l m : List α, Canon.tensorList F (l ++ m) ≅ listObj id (l.map F ++ m.map F)
  | [], m => listIso F m
  | a :: l, m => whiskerLeftIso (F a) (joinIso l m)

/-- The identifications of the products respect the rebracketing of a concatenation. -/
theorem joinIso_hom_comp_appIso_hom (l m : List α) :
    (joinIso F l m).hom ≫ (appIso id (l.map F) (m.map F)).hom =
      (Canon.tensorListAppendIso F l m).hom ≫ ((listIso F l).hom ⊗ₘ (listIso F m).hom) := by
  induction l with
  | nil =>
    change (listIso F m).hom ≫ (λ_ _).inv = (λ_ _).inv ≫ (𝟙 _ ⊗ₘ (listIso F m).hom)
    simp
  | cons a l ih =>
    change F a ◁ (joinIso F l m).hom ≫ F a ◁ (appIso id (l.map F) (m.map F)).hom ≫ (α_ _ _ _).inv =
      (F a ◁ (Canon.tensorListAppendIso F l m).hom ≫ (α_ _ _ _).inv) ≫
        (F a ◁ (listIso F l).hom ⊗ₘ (listIso F m).hom)
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ih, MonoidalCategory.whiskerLeft_comp]
    simp [tensorHom_def]

end Products

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The rotation of a morphism into a product of two objects is the official one. -/
theorem rotateHom_eq_rotateLast {V W : C} (f : 𝟙_ C ⟶ V ⊗ W) :
    letI := PivotalCategoryB.toOther C
    Canon.rotateHom f = TensorCat.rotateLast V W f := by
  let := PivotalCategoryB.toOther C
  obtain ⟨g, rfl⟩ := Canon.exists_eq_coevaluation_comp f
  refine Eq.trans ?_ (TensorCat.rotateLast_coevaluation_comp g).symm
  rw [Canon.rotateHom_comp_whiskerLeft, Canon.rotateHom_coevaluation, Canon.pivotalCoevaluation,
    Category.assoc, whisker_exchange, ← Category.assoc, ← coevaluation_comp_rightAdjointMate,
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  rfl

/-- The rotation of a morphism into a product `L ⊗ (V ⊗ 𝟙)`, compared along an isomorphism of the
first factor. -/
theorem rotateHom_comp_rightUnitor {L L' V P P' : C} (f : 𝟙_ C ⟶ P) (j : P ⟶ P') (e : L ⟶ L')
    (p : P ⟶ L ⊗ (V ⊗ 𝟙_ C)) (p' : P' ⟶ L' ⊗ (V ⊗ 𝟙_ C))
    (h : j ≫ p' = p ≫ (e ⊗ₘ V ◁ 𝟙 (𝟙_ C))) :
    letI := PivotalCategoryB.toOther C
    (Canon.rotateHom (f ≫ p) ≫ (α_ V (𝟙_ C) L).hom ≫ V ◁ (λ_ L).hom) ≫ V ◁ e =
      TensorCat.rotateLast L' V ((f ≫ j) ≫ p' ≫ L' ◁ (ρ_ V).hom) := by
  let := PivotalCategoryB.toOther C
  have h' : (f ≫ j) ≫ p' ≫ L' ◁ (ρ_ V).hom = ((f ≫ p) ≫ L ◁ (ρ_ V).hom) ≫ e ▷ V := by
    rw [Category.assoc, reassoc_of% h, MonoidalCategory.whiskerLeft_id, tensorHom_id,
      ← whisker_exchange, Category.assoc, Category.assoc]
  rw [h', TensorCat.rotateLast_naturality_left, ← rotateHom_eq_rotateLast,
    Canon.rotateHom_comp_whiskerLeft, triangle]

variable (k : Type x) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {α : Type w} (F : α → C)

/-- Rotating all factors but the last to the end is the official cyclic isomorphism, which carries
the last factor around to the front. -/
theorem rotateBlock_singleton_eq_cyclicIso (l : List α) (a : α)
    (f : 𝟙_ C ⟶ Canon.tensorList F (l ++ [a])) :
    letI := PivotalCategoryB.toOther C
    Canon.rotateBlock F l [a] f ≫ (listIso F (a :: l)).hom =
      TensorCat.cyclicIso k (l.map F) (F a) (f ≫ (joinIso F l [a]).hom) :=
  rotateHom_comp_rightUnitor f (joinIso F l [a]).hom (listIso F l).hom
    (Canon.tensorListAppendIso F l [a]).hom (appIso id (l.map F) [F a]).hom
    (joinIso_hom_comp_appIso_hom F l [a])

/-- Rotating the first factor to the end is the inverse of the official cyclic isomorphism. -/
theorem rotateBlock_eq_cyclicIso_symm (l : List α) (a : α)
    (f : 𝟙_ C ⟶ Canon.tensorList F ([a] ++ l)) :
    letI := PivotalCategoryB.toOther C
    Canon.rotateBlock F [a] l f ≫ (joinIso F l [a]).hom =
      (TensorCat.cyclicIso k (l.map F) (F a)).symm (f ≫ (listIso F (a :: l)).hom) := by
  let := PivotalCategoryB.toOther C
  rw [LinearEquiv.eq_symm_apply, ← rotateBlock_singleton_eq_cyclicIso,
    Canon.rotateBlock_rotateBlock]

end Published3.Links.CyclicRotation
