import Canon.Lemmas.TensorCat.PivotalOfDuals

/-!
# Rotation of pairings and double duals

In a monoidal category a *pairing* of `Y` with `X` is a morphism `Y ⊗ X ⟶ 𝟙`. A *rotation of
pairings* turns every pairing of `Y` with `X` into a pairing of `X` with `Y`, naturally in the two
objects, in such a way that two rotations undo each other and that moving a tensor product `Y ⊗ Z`
past `X` is the same as moving first `Y` and then `Z`.

If `X` has a right dual `Y` and `Y` has a right dual `Z`, the rotated evaluation `X ⊗ Y ⟶ 𝟙`
corresponds to a morphism `X ⟶ Z`. This file proves that it is an isomorphism, natural in `X` and
compatible with the tensor product: the laws of a pivotal structure.

## Main definitions

* `Published.Links.PairingRotation D`: a rotation of pairings on the monoidal category `D`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Published.Links

/-- A rotation of pairings on a monoidal category `D`: a natural way to turn pairings
`Y ⊗ X ⟶ 𝟙` into pairings `X ⊗ Y ⟶ 𝟙`, which is its own inverse and moves a tensor product
`Y ⊗ Z` past `X` by moving first `Y` and then `Z`. -/
structure PairingRotation (D : Type u) [Category.{v} D] [MonoidalCategory D] where
  /-- The rotated pairing. -/
  rot {X Y : D} : (Y ⊗ X ⟶ 𝟙_ D) → (X ⊗ Y ⟶ 𝟙_ D)
  /-- Two rotations undo each other. -/
  rot_rot {X Y : D} (e : Y ⊗ X ⟶ 𝟙_ D) : rot (rot e) = e
  /-- Rotation is natural in the second factor. -/
  rot_whiskerLeft {X X' Y : D} (g : X' ⟶ X) (e : Y ⊗ X ⟶ 𝟙_ D) :
    rot (Y ◁ g ≫ e) = g ▷ Y ≫ rot e
  /-- A tensor product is moved one factor after the other. -/
  rot_tensor {X Y Z : D} (e : Y ⊗ (Z ⊗ X) ⟶ 𝟙_ D) :
    rot ((α_ Y Z X).hom ≫ e) = (α_ X Y Z).inv ≫ rot ((α_ Z X Y).inv ≫ rot e)

namespace PairingRotation

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- The morphism `X ⟶ Y'` that corresponds to a pairing of `X` with `Y`, followed by the
evaluation of the duality of `Y` and `Y'`, is the pairing. -/
theorem tensorRightHomEquiv_evaluation {X Y Y' : D} [ExactPairing Y Y'] (f : X ⊗ Y ⟶ 𝟙_ D) :
    (tensorRightHomEquiv X Y Y' (𝟙_ D) f ≫ (λ_ Y').hom) ▷ Y ≫ ε_ Y Y' = f := by
  conv_rhs => rw [← (tensorRightHomEquiv X Y Y' (𝟙_ D)).symm_apply_apply f]
  change _ = tensorRightHomEquiv X Y Y' (𝟙_ D) f ▷ Y ≫ (α_ _ _ _).hom ≫ 𝟙_ D ◁ ε_ Y Y' ≫
    (ρ_ _).hom
  monoidal

/-- The morphism `X ⟶ Y` that corresponds to a pairing of `Y'` with `X`, followed by the
evaluation of the duality of `Y` and `Y'`, is the pairing. -/
theorem tensorLeftHomEquiv_evaluation {X Y Y' : D} [ExactPairing Y Y'] (f : Y' ⊗ X ⟶ 𝟙_ D) :
    Y' ◁ (tensorLeftHomEquiv X Y Y' (𝟙_ D) f ≫ (ρ_ Y).hom) ≫ ε_ Y Y' = f := by
  conv_rhs => rw [← (tensorLeftHomEquiv X Y Y' (𝟙_ D)).symm_apply_apply f]
  change _ = Y' ◁ tensorLeftHomEquiv X Y Y' (𝟙_ D) f ≫ (α_ _ _ _).inv ≫ ε_ Y Y' ▷ 𝟙_ D ≫
    (λ_ _).hom
  monoidal

/-- A morphism into an object `B` with right dual `B'` is determined by its composite with the
evaluation `B' ⊗ B ⟶ 𝟙`. -/
theorem eq_of_whiskerLeft_comp_evaluation_eq {A B B' : D} [ExactPairing B B'] {g g' : A ⟶ B}
    (h : B' ◁ g ≫ ε_ B B' = B' ◁ g' ≫ ε_ B B') : g = g' := by
  have key : ∀ t : A ⟶ B,
      (tensorLeftHomEquiv A B B' (𝟙_ D)).symm (t ≫ (ρ_ B).inv) = B' ◁ t ≫ ε_ B B' := by
    intro t
    change B' ◁ (t ≫ (ρ_ B).inv) ≫ (α_ _ _ _).inv ≫ ε_ B B' ▷ 𝟙_ D ≫ (λ_ _).hom = _
    monoidal
  rw [← key, ← key, Equiv.apply_eq_iff_eq, cancel_mono] at h
  exact h

variable (r : PairingRotation D)

/-- Rotation is natural in the first factor. -/
theorem rot_whiskerRight {X Y Y' : D} (g : Y' ⟶ Y) (e : Y ⊗ X ⟶ 𝟙_ D) :
    r.rot (g ▷ X ≫ e) = X ◁ g ≫ r.rot e := by
  rw [← r.rot_rot (X ◁ g ≫ r.rot e), r.rot_whiskerLeft, r.rot_rot]

/-- The morphism `X ⟶ Z` of a rotated evaluation is split mono, for a right dual `Y` of `X` and a
right dual `Z` of `Y`. -/
theorem hom_inv_id (X Y Z : D) [ExactPairing X Y] [ExactPairing Y Z] :
    (tensorRightHomEquiv X Y Z (𝟙_ D) (r.rot (ε_ X Y)) ≫ (λ_ Z).hom) ≫
      tensorLeftHomEquiv Z X Y (𝟙_ D) (r.rot (ε_ Y Z)) ≫ (ρ_ X).hom = 𝟙 X := by
  apply eq_of_whiskerLeft_comp_evaluation_eq (B' := Y)
  rw [whiskerLeft_comp, Category.assoc, tensorLeftHomEquiv_evaluation, ← rot_whiskerRight,
    tensorRightHomEquiv_evaluation, rot_rot, whiskerLeft_id, Category.id_comp]

/-- The morphism `X ⟶ Z` of a rotated evaluation is split epi, for a right dual `Y` of `X` and a
right dual `Z` of `Y`. -/
theorem inv_hom_id (X Y Z : D) [ExactPairing X Y] [ExactPairing Y Z] :
    (tensorLeftHomEquiv Z X Y (𝟙_ D) (r.rot (ε_ Y Z)) ≫ (ρ_ X).hom) ≫
      tensorRightHomEquiv X Y Z (𝟙_ D) (r.rot (ε_ X Y)) ≫ (λ_ Z).hom = 𝟙 Z := by
  apply PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := Y)
  rw [comp_whiskerRight, Category.assoc, tensorRightHomEquiv_evaluation, ← rot_whiskerLeft,
    tensorLeftHomEquiv_evaluation, rot_rot, id_whiskerRight, Category.id_comp]

/-- Rotating the nested pairing `Y' ⊗ X' ⊗ X ⊗ Y ⟶ 𝟙` of two pairings gives the nested pairing
`X ⊗ Y ⊗ Y' ⊗ X' ⟶ 𝟙` of the rotated pairings. -/
theorem rot_nested {X X' Y Y' : D} (e : X' ⊗ X ⟶ 𝟙_ D) (e' : Y' ⊗ Y ⟶ 𝟙_ D) :
    r.rot (X := X ⊗ Y) (Y := Y' ⊗ X') (𝟙 _ ⊗≫ Y' ◁ (e ▷ Y) ⊗≫ e') =
      𝟙 _ ⊗≫ X ◁ (r.rot e' ▷ X') ⊗≫ r.rot e := by
  have h1 : (𝟙 _ ⊗≫ Y' ◁ (e ▷ Y) ⊗≫ e' : (Y' ⊗ X') ⊗ (X ⊗ Y) ⟶ 𝟙_ D) =
      (α_ Y' X' (X ⊗ Y)).hom ≫ Y' ◁ ((α_ X' X Y).inv ≫ e ▷ Y ≫ (λ_ Y).hom) ≫ e' := by
    monoidal
  have h2 : (α_ X' (X ⊗ Y) Y').inv ≫ ((α_ X' X Y).inv ≫ e ▷ Y ≫ (λ_ Y).hom) ▷ Y' ≫ r.rot e' =
      X' ◁ ((α_ X Y Y').hom ≫ X ◁ r.rot e' ≫ (ρ_ X).hom) ≫ e := by
    calc
      _ = 𝟙 _ ⊗≫ (e ▷ (Y ⊗ Y') ≫ 𝟙_ D ◁ r.rot e') ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((X' ⊗ X) ◁ r.rot e' ≫ e ▷ 𝟙_ D) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = _ := by monoidal
  rw [h1, r.rot_tensor, r.rot_whiskerLeft, h2, r.rot_whiskerLeft]
  monoidal

variable [RightRigidCategory D] {a : ∀ X : D, X ⟶ ((Xᘁ : D)ᘁ : D)}
  (ha : ∀ X : D, a X ▷ (Xᘁ : D) ≫ ε_ (Xᘁ : D) ((Xᘁ : D)ᘁ : D) = r.rot (ε_ X (Xᘁ : D)))

include ha

/-- The morphisms `X ⟶ Xᘁᘁ` that correspond to the rotated evaluations are natural. -/
theorem naturality {X Y : D} (f : X ⟶ Y) :
    f ≫ a Y = a X ≫ rightAdjointMate (rightAdjointMate f) := by
  apply PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := (Yᘁ : D))
  rw [comp_whiskerRight, Category.assoc, ha, ← rot_whiskerLeft, comp_whiskerRight,
    Category.assoc, rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, ha,
    ← rot_whiskerRight, rightAdjointMate_comp_evaluation]

/-- The morphisms `X ⟶ Xᘁᘁ` that correspond to the rotated evaluations are compatible with the
tensor product. -/
theorem tensor (X Y : D) : a (X ⊗ Y) ≫ doubleDualTensorHom X Y = a X ⊗ₘ a Y := by
  apply PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := (Yᘁ : D) ⊗ (Xᘁ : D))
    (B' := ((Xᘁ : D)ᘁ : D) ⊗ ((Yᘁ : D)ᘁ : D))
  have h : (rightDualTensorIso X Y).inv ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ : D) =
      𝟙 _ ⊗≫ (Yᘁ : D) ◁ (ε_ X (Xᘁ : D) ▷ Y) ⊗≫ ε_ Y (Yᘁ : D) :=
    (PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation _ HasRightDual.exact).trans
      ExactPairing.tensor_evaluation
  have hL : (a (X ⊗ Y) ≫ doubleDualTensorHom X Y) ▷ ((Yᘁ : D) ⊗ (Xᘁ : D)) ≫
        ε_ ((Yᘁ : D) ⊗ (Xᘁ : D)) (((Xᘁ : D)ᘁ : D) ⊗ ((Yᘁ : D)ᘁ : D)) =
      𝟙 _ ⊗≫ X ◁ (r.rot (ε_ Y (Yᘁ : D)) ▷ (Xᘁ : D)) ⊗≫ r.rot (ε_ X (Xᘁ : D)) := by
    rw [← rot_nested, ← h, rot_whiskerRight, ← ha]
    dsimp only [doubleDualTensorHom, rightDualTensorIso]
    simp only [comp_whiskerRight, Category.assoc]
    rw [PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation,
      rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc]
  rw [hL, ← ha, ← ha, ExactPairing.tensor_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ ((a Y ▷ (Yᘁ : D)) ▷ (Xᘁ : D)) ⊗≫
          (X ◁ (ε_ (Yᘁ : D) ((Yᘁ : D)ᘁ : D) ▷ (Xᘁ : D)) ≫ a X ▷ (𝟙_ D ⊗ (Xᘁ : D))) ⊗≫
          ε_ (Xᘁ : D) ((Xᘁ : D)ᘁ : D) := by
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((a Y ▷ (Yᘁ : D)) ▷ (Xᘁ : D)) ⊗≫
          (a X ▷ ((((Yᘁ : D)ᘁ : D) ⊗ (Yᘁ : D)) ⊗ (Xᘁ : D)) ≫
            ((Xᘁ : D)ᘁ : D) ◁ (ε_ (Yᘁ : D) ((Yᘁ : D)ᘁ : D) ▷ (Xᘁ : D))) ⊗≫
          ε_ (Xᘁ : D) ((Xᘁ : D)ᘁ : D) := by
      rw [whisker_exchange]
    _ = _ := by
      rw [tensorHom_def']
      monoidal

end PairingRotation

end Published.Links
