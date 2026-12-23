/-
Half-braidings read for the reversed tensor product.
-/
import Canon.PrTensor.MultiplicationOpposite
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Half-braidings and the reversed tensor product

The inverse of a half-braiding `z ⊗ x ≅ x ⊗ z` is a half-braiding for the reversed tensor product.
This file has the identities behind it, the change of the order of tensor products by a braiding,
the passage of a tensor product of two central objects from one side of an object to the other, and
the monoidal structure of a monoidal functor of two variables with the variables exchanged.
-/

universe v u v₁ u₁ v₂ u₂ v₃ u₃

namespace Published2.CentralOpposite

open CategoryTheory MonoidalCategory PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal

section Identities

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- The inverse of a half-braiding at a tensor product, through its inverses at the factors. -/
theorem halfBraiding_inv_tensor {X : D} (b : HalfBraiding X) (U V : D) :
    (b.β (V ⊗ U)).inv = (α_ V U X).hom ≫ V ◁ (b.β U).inv ≫ (α_ V X U).inv ≫
      (b.β V).inv ▷ U ≫ (α_ X V U).hom := by
  rw [← cancel_epi (b.β (V ⊗ U)).hom, Iso.hom_inv_id, b.monoidal]
  simp

/-- The inverse of a half-braiding is natural. -/
theorem halfBraiding_inv_naturality {X : D} (b : HalfBraiding X) {U V : D} (f : U ⟶ V) :
    f ▷ X ≫ (b.β V).inv = (b.β U).inv ≫ X ◁ f := by
  rw [Iso.comp_inv_eq, Category.assoc, b.naturality f, Iso.inv_hom_id_assoc]

/-- A morphism of the Drinfeld centre commutes with the inverse half-braidings. -/
theorem hom_comm_inv {X Y : Center D} (f : X ⟶ Y) (U : D) :
    U ◁ f.f ≫ (Y.2.β U).inv = (X.2.β U).inv ≫ f.f ▷ U := by
  rw [Iso.comp_inv_eq, Category.assoc, f.comm U, Iso.inv_hom_id_assoc]

/-- The inverse half-braiding of a tensor product in the Drinfeld centre. -/
theorem tensor_β_inv (Z W : Center D) (U : D) :
    ((W ⊗ Z).2.β U).inv = (α_ U W.1 Z.1).inv ≫ (W.2.β U).inv ▷ Z.1 ≫ (α_ W.1 U Z.1).hom ≫
      W.1 ◁ (Z.2.β U).inv ≫ (α_ W.1 Z.1 U).inv := by
  simp [Center.tensor_β]

/-- The inverse of the braiding of the Drinfeld centre, on underlying objects. -/
theorem braiding_inv_f (Z W : Center D) : (Center.braiding Z W).inv.f = (Z.2.β W.1).inv := by
  apply Iso.inv_ext'
  rw [← Center.braiding_hom_f, ← Center.comp_f, Iso.hom_inv_id]
  rfl

/-- The inverse half-braiding of the unit object of the Drinfeld centre. -/
theorem unit_β_inv (U : D) : ((𝟙_ (Center D)).2.β U).inv = (ρ_ U).hom ≫ (λ_ U).inv :=
  rfl

/-- Moving three factors into the opposite order by braidings does not depend on the bracketing. -/
theorem braiding_reverse_associativity [BraidedCategory D] (X Y Z : D) :
    Z ◁ (β_ Y X).hom ≫ (β_ Z (X ⊗ Y)).hom ≫ (α_ X Y Z).hom =
      (α_ Z Y X).inv ≫ (β_ Z Y).hom ▷ X ≫ (β_ (Y ⊗ Z) X).hom := by
  rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (BraidedCategory.yang_baxter Z Y X).symm

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] [BraidedCategory P]
  (F : P ⥤ D) [F.Monoidal]

/-- The tensorators of a monoidal functor out of a braided category, followed by the image of the
braiding, are associative for the reversed tensor product. -/
theorem μ_braiding_associativity (X Y Z : P) :
    F.obj Z ◁ (μ F Y X ≫ F.map (β_ Y X).hom) ≫ (μ F Z (X ⊗ Y) ≫ F.map (β_ Z (X ⊗ Y)).hom) ≫
        F.map (α_ X Y Z).hom =
      (α_ (F.obj Z) (F.obj Y) (F.obj X)).inv ≫ (μ F Z Y ≫ F.map (β_ Z Y).hom) ▷ F.obj X ≫
        μ F (Y ⊗ Z) X ≫ F.map (β_ (Y ⊗ Z) X).hom := by
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [μ_natural_right_assoc, μ_natural_left_assoc, ← F.map_comp, ← F.map_comp, ← F.map_comp,
    braiding_reverse_associativity, F.map_comp (α_ Z Y X).inv,
    Functor.LaxMonoidal.associativity_inv_assoc]

end Identities

section Passage

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]
  {X Y Z : Center D} (m : X ⊗ Y ⟶ Z) (c : D)

/-- To pass `X ⊗ Y` from the right of an object `c` to its left is to pass `Y` over `c ⊗ X`, then
`X` over `c`, and to exchange the two. -/
theorem whiskerLeft_f_β_inv_right :
    (c ◁ m.f) ≫ (Z.2.β c).inv = (α_ c X.1 Y.1).inv ≫ (Y.2.β (c ⊗ X.1)).inv ≫
      (Y.1 ◁ (X.2.β c).inv) ≫ (α_ Y.1 X.1 c).inv ≫ (((Y.2.β X.1).hom ≫ m.f) ▷ c) := by
  have h (g : X.1 ⊗ Y.1 ⟶ Z.1)
      (hg : (g ▷ c) ≫ (Z.2.β c).hom = ((X ⊗ Y).2.β c).hom ≫ (c ◁ g)) :
      (c ◁ g) ≫ (Z.2.β c).inv = (α_ c X.1 Y.1).inv ≫ (Y.2.β (c ⊗ X.1)).inv ≫
        (Y.1 ◁ (X.2.β c).inv) ≫ (α_ Y.1 X.1 c).inv ≫ (((Y.2.β X.1).hom ≫ g) ▷ c) := by
    have h1 : (Y.2.β (c ⊗ X.1)).inv ≫ (Y.1 ◁ (X.2.β c).inv) =
        ((X.2.β c).inv ▷ Y.1) ≫ (Y.2.β (X.1 ⊗ c)).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← Y.2.naturality, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    have h2 : (Y.2.β (X.1 ⊗ c)).inv ≫ (α_ Y.1 X.1 c).inv ≫ ((Y.2.β X.1).hom ▷ c) =
        (α_ X.1 c Y.1).hom ≫ (X.1 ◁ (Y.2.β c).inv) ≫ (α_ X.1 Y.1 c).inv := by
      rw [Iso.inv_comp_eq, Y.2.monoidal]
      simp
    rw [comp_whiskerRight, reassoc_of% h1, reassoc_of% h2, Iso.comp_inv_eq]
    simp only [Category.assoc, hg, Center.tensor_β]
    simp
  exact h m.f (m.comm c)

/-- To exchange `Y ⊗ X` and to pass it from the right of an object `c` to its left is to pass `Y`
over `c` and then `X` over `Y ⊗ c`. -/
theorem whiskerLeft_f_β_inv_left :
    (c ◁ ((X.2.β Y.1).inv ≫ m.f)) ≫ (Z.2.β c).inv = (α_ c Y.1 X.1).inv ≫
      ((Y.2.β c).inv ▷ X.1) ≫ (X.2.β (Y.1 ⊗ c)).inv ≫ (α_ X.1 Y.1 c).inv ≫ (m.f ▷ c) := by
  have h (g : X.1 ⊗ Y.1 ⟶ Z.1)
      (hg : (g ▷ c) ≫ (Z.2.β c).hom = ((X ⊗ Y).2.β c).hom ≫ (c ◁ g)) :
      (c ◁ ((X.2.β Y.1).inv ≫ g)) ≫ (Z.2.β c).inv = (α_ c Y.1 X.1).inv ≫
        ((Y.2.β c).inv ▷ X.1) ≫ (X.2.β (Y.1 ⊗ c)).inv ≫ (α_ X.1 Y.1 c).inv ≫ (g ▷ c) := by
    have h1 : ((Y.2.β c).inv ▷ X.1) ≫ (X.2.β (Y.1 ⊗ c)).inv =
        (X.2.β (c ⊗ Y.1)).inv ≫ (X.1 ◁ (Y.2.β c).inv) := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← X.2.naturality, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    have h2 : (X.2.β (c ⊗ Y.1)).inv = (α_ c Y.1 X.1).hom ≫ (c ◁ (X.2.β Y.1).inv) ≫
        (α_ c X.1 Y.1).inv ≫ ((X.2.β c).inv ▷ Y.1) ≫ (α_ X.1 c Y.1).hom := by
      rw [← cancel_epi (X.2.β (c ⊗ Y.1)).hom, Iso.hom_inv_id, X.2.monoidal]
      simp
    rw [reassoc_of% h1, h2, Iso.comp_inv_eq]
    simp only [Category.assoc, hg, Center.tensor_β]
    simp
  exact h m.f (m.comm c)

end Passage

section Prod

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {B : Type u₂} [Category.{v₂} B]
  [MonoidalCategory B] {P : Type u₃} [Category.{v₃} P] [MonoidalCategory P]

/-- The braiding of `A × B` given by a braiding of `A` and a braiding of `B`. -/
@[instance_reducible]
def prodBraiding (a : BraidedCategory A) (b : BraidedCategory B) : BraidedCategory (A × B) where
  braiding p q := (a.braiding p.1 q.1).prod (b.braiding p.2 q.2)
  braiding_naturality_right p _ _ f :=
    Prod.ext (a.braiding_naturality_right p.1 f.1) (b.braiding_naturality_right p.2 f.2)
  braiding_naturality_left f r :=
    Prod.ext (a.braiding_naturality_left f.1 r.1) (b.braiding_naturality_left f.2 r.2)
  hexagon_forward p q r :=
    Prod.ext (a.hexagon_forward p.1 q.1 r.1) (b.hexagon_forward p.2 q.2 r.2)
  hexagon_reverse p q r :=
    Prod.ext (a.hexagon_reverse p.1 q.1 r.1) (b.hexagon_reverse p.2 q.2 r.2)

/-- The monoidal structure of a monoidal functor of two variables with the variables exchanged: its
structure morphism at `(b, a)` and `(b', a')` is that of `F` at `(a, b)` and `(a', b')`. -/
@[instance_reducible]
def swapMonoidal (F : A × B ⥤ P) [F.Monoidal] : (CategoryTheory.Prod.swap B A ⋙ F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso F
      μIso := fun X Y => Functor.Monoidal.μIso F X.swap Y.swap
      μIso_hom_natural_left := fun f Z => μ_natural_left F (Prod.mkHom f.2 f.1) Z.swap
      μIso_hom_natural_right := fun Z f => μ_natural_right F Z.swap (Prod.mkHom f.2 f.1)
      associativity := fun X Y Z => Functor.LaxMonoidal.associativity F X.swap Y.swap Z.swap
      left_unitality := fun X => Functor.LaxMonoidal.left_unitality F X.swap
      right_unitality := fun X => Functor.LaxMonoidal.right_unitality F X.swap }

end Prod

end Published2.CentralOpposite
