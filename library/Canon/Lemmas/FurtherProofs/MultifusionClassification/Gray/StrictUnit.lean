import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Central
import Canon.TensorCat.ProdBraided

/-!
# Strict functors to the endomorphisms of a unit

A functor to the endomorphisms of a unit of a linear Gray category is strict if it takes tensor
products to composites and the structure morphisms to identities.  It is then monoidal; in two
variables it is braided if it takes pairs of braidings to braidings.

* `Cells.IsStrictTensor`: strict functors.
* `Cells.IsStrictTensor.coreMonoidal`: they are monoidal.
* `Cells.IsStrictTensor.isProdBraided`: they are braided.
-/

universe w u v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.Cells

open MonoidalCategory

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i : ι} {B : Type u₁}
  [Category.{v₁} B] [MonoidalCategory B]

/-- A functor to the endomorphisms of a unit is strict if it takes tensor products to composites and
the structure morphisms to identities. -/
structure IsStrictTensor (F : B ⥤ D.EndUnit i) : Prop where
  /-- The value at the unit is the identity. -/
  unit : 𝟙 (D.unit i) = F.obj (𝟙_ B)
  /-- The values at tensor products are composites. -/
  mul (x y : B) : F.obj x ≫ F.obj y = F.obj (x ⊗ y)
  /-- The values of morphisms are whiskered on the right. -/
  whiskerRight {x x' : B} (a : x ⟶ x') (y : B) :
    cell (F.map (a ▷ y)) = right (F.obj y) (cell (F.map a))
  /-- The values of morphisms are whiskered on the left. -/
  whiskerLeft (x : B) {y y' : B} (a : y ⟶ y') :
    cell (F.map (x ◁ a)) = left (F.obj x) (cell (F.map a))
  /-- The associators are taken to identities. -/
  associator (x y z : B) : cell (F.map (α_ x y z).hom) = 1
  /-- The left unitors are taken to identities. -/
  leftUnitor (x : B) : cell (F.map (λ_ x).hom) = 1
  /-- The right unitors are taken to identities. -/
  rightUnitor (x : B) : cell (F.map (ρ_ x).hom) = 1

/-- Strict functors are monoidal. -/
def IsStrictTensor.coreMonoidal {F : B ⥤ D.EndUnit i} (hF : IsStrictTensor F) : F.CoreMonoidal where
  εIso := eqToIso hF.unit
  μIso x y := eqToIso (hF.mul x y)
  μIso_hom_natural_left {x x'} a y := by
    change Bicategory.whiskerRight (F.map a) (F.obj y) ≫ eqToHom (hF.mul x' y) =
      eqToHom (hF.mul x y) ≫ F.map (a ▷ y)
    refine cell_injective ?_
    rw [cell_comp, cell_comp, ← right_cell, cell_eqToHom, cell_eqToHom, mul_one, one_mul]
    exact (hF.whiskerRight a y).symm
  μIso_hom_natural_right {y y'} x a := by
    change Bicategory.whiskerLeft (F.obj x) (F.map a) ≫ eqToHom (hF.mul x y') =
      eqToHom (hF.mul x y) ≫ F.map (x ◁ a)
    refine cell_injective ?_
    rw [cell_comp, cell_comp, ← left_cell, cell_eqToHom, cell_eqToHom, mul_one, one_mul]
    exact (hF.whiskerLeft x a).symm
  associativity x y z := by
    change Bicategory.whiskerRight (eqToHom (hF.mul x y)) (F.obj z) ≫
        eqToHom (hF.mul (x ⊗ y) z) ≫ F.map (α_ x y z).hom =
      (Bicategory.associator _ _ _).hom ≫
      Bicategory.whiskerLeft (F.obj x) (eqToHom (hF.mul y z)) ≫ eqToHom (hF.mul x (y ⊗ z))
    refine cell_injective ?_
    rw [cell_comp, cell_comp, cell_comp, cell_comp, cell_associator_hom, ← right_cell, ← left_cell,
      hF.associator]
    simp only [cell_eqToHom, map_one, one_mul]
  left_unitality x := by
    change (Bicategory.leftUnitor _).hom = Bicategory.whiskerRight (eqToHom hF.unit) (F.obj x) ≫
      eqToHom (hF.mul (𝟙_ B) x) ≫ F.map (λ_ x).hom
    refine cell_injective ?_
    rw [cell_comp, cell_comp, cell_leftUnitor_hom, ← right_cell, hF.leftUnitor]
    simp only [cell_eqToHom, map_one, one_mul]
  right_unitality x := by
    change (Bicategory.rightUnitor _).hom = Bicategory.whiskerLeft (F.obj x) (eqToHom hF.unit) ≫
      eqToHom (hF.mul x (𝟙_ B)) ≫ F.map (ρ_ x).hom
    refine cell_injective ?_
    rw [cell_comp, cell_comp, cell_rightUnitor_hom, ← left_cell, hF.rightUnitor]
    simp only [cell_eqToHom, map_one, one_mul]

/-- Strict functors of two variables that preserve the braidings. -/
theorem IsStrictTensor.isProdBraided {B' : Type u₂} [Category.{v₂} B'] [MonoidalCategory B']
    [BraidedCategory B] [BraidedCategory B'] {T : B × B' ⥤ D.EndUnit i} (hT : IsStrictTensor T)
    (h : ∀ x x' y y', cell (T.map (Prod.mkHom (β_ x x').hom (β_ y y').hom)) =
      crossInv D (T.obj (x', y')) (T.obj (x, y))) :
    @TensorCat.IsProdBraided _ _ _ _ _ _ _ _ _ _ _ _ T hT.coreMonoidal.toMonoidal := by
  intro x x' y y'
  change eqToHom (hT.mul (x, y) (x', y')) ≫ T.map (Prod.mkHom (β_ x x').hom (β_ y y').hom) =
    (β_ (T.obj (x, y)) (T.obj (x', y'))).hom ≫ eqToHom (hT.mul (x', y') (x, y))
  refine cell_injective ?_
  rw [cell_comp, cell_comp, cell_braiding, h]
  simp only [cell_eqToHom, one_mul, mul_one]

end FurtherProofs.Cells
