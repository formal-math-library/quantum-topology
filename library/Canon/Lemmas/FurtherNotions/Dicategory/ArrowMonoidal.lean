/-
Tensor products of morphisms.
-/
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetric monoidal category of morphisms

The morphisms of a symmetric monoidal category `G` are the objects of a symmetric monoidal category
`Arrow G`. A monoidal natural transformation of functors to `G` is a functor to `Arrow G`.

## Main definitions

* `FurtherNotions.ArrowMonoidal.monoidal`, `FurtherNotions.ArrowMonoidal.symmetric`: tensor products of
  morphisms.
* `FurtherNotions.ArrowMonoidal.toArrow`: the functor of a natural transformation.
-/

noncomputable section

namespace FurtherNotions.ArrowMonoidal

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal

variable {G : Type*} [Category G] [MonoidalCategory G]

/-- Morphisms of a monoidal category have tensor products. -/
abbrev monoidal : MonoidalCategory (Arrow G) where
  tensorObj f g := Arrow.mk (f.hom ⊗ₘ g.hom)
  tensorHom m n := Arrow.homMk (m.left ⊗ₘ n.left) (m.right ⊗ₘ n.right)
    (by simp [tensorHom_comp_tensorHom])
  whiskerLeft f _ _ m := Arrow.homMk (f.left ◁ m.left) (f.right ◁ m.right)
    (by simp [← id_tensorHom, tensorHom_comp_tensorHom])
  whiskerRight m f := Arrow.homMk (m.left ▷ f.left) (m.right ▷ f.right)
    (by simp [← tensorHom_id, tensorHom_comp_tensorHom])
  tensorUnit := Arrow.mk (𝟙 (𝟙_ G))
  associator f g h := Arrow.isoMk (α_ _ _ _) (α_ _ _ _) (by simp)
  leftUnitor f := Arrow.isoMk (λ_ _) (λ_ _) (by simp)
  rightUnitor f := Arrow.isoMk (ρ_ _) (ρ_ _) (by simp)
  tensorHom_def _ _ := by ext <;> simp [tensorHom_def]
  id_tensorHom_id _ _ := by ext <;> simp
  tensorHom_comp_tensorHom _ _ _ _ := by ext <;> simp
  whiskerLeft_id _ _ := by ext <;> simp
  id_whiskerRight _ _ := by ext <;> simp
  associator_naturality _ _ _ := by ext <;> simp
  leftUnitor_naturality _ := by ext <;> simp
  rightUnitor_naturality _ := by ext <;> simp
  pentagon _ _ _ _ := by ext <;> simp
  triangle _ _ := by ext <;> simp

attribute [local instance] monoidal

variable [SymmetricCategory G]

/-- The tensor product of morphisms is symmetric. -/
abbrev symmetric : SymmetricCategory (Arrow G) where
  braiding f g := Arrow.isoMk (β_ f.left g.left) (β_ f.right g.right)
    (BraidedCategory.braiding_naturality f.hom g.hom).symm
  braiding_naturality_right f _ _ m := Arrow.hom_ext _ _
    (BraidedCategory.braiding_naturality_right f.left m.left)
    (BraidedCategory.braiding_naturality_right f.right m.right)
  braiding_naturality_left m f := Arrow.hom_ext _ _
    (BraidedCategory.braiding_naturality_left m.left f.left)
    (BraidedCategory.braiding_naturality_left m.right f.right)
  hexagon_forward f g h := Arrow.hom_ext _ _
    (BraidedCategory.hexagon_forward f.left g.left h.left)
    (BraidedCategory.hexagon_forward f.right g.right h.right)
  hexagon_reverse f g h := Arrow.hom_ext _ _
    (BraidedCategory.hexagon_reverse f.left g.left h.left)
    (BraidedCategory.hexagon_reverse f.right g.right h.right)
  symmetry f g := Arrow.hom_ext _ _ (SymmetricCategory.symmetry f.left g.left)
    (SymmetricCategory.symmetry f.right g.right)

attribute [local instance] symmetric

/-- The source of morphisms is a symmetric monoidal functor. -/
abbrev leftBraided : (Arrow.leftFunc (C := G)).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun x y z => by
        show 𝟙 (x.left ⊗ y.left) ▷ z.left ≫ 𝟙 ((x.left ⊗ y.left) ⊗ z.left) ≫
          (α_ x.left y.left z.left).hom = (α_ x.left y.left z.left).hom ≫
            x.left ◁ 𝟙 (y.left ⊗ z.left) ≫ 𝟙 (x.left ⊗ y.left ⊗ z.left)
        simp
      left_unitality := fun x => by
        show (λ_ x.left).hom = 𝟙 (𝟙_ G) ▷ x.left ≫ 𝟙 (𝟙_ G ⊗ x.left) ≫ (λ_ x.left).hom
        simp
      right_unitality := fun x => by
        show (ρ_ x.left).hom = x.left ◁ 𝟙 (𝟙_ G) ≫ 𝟙 (x.left ⊗ 𝟙_ G) ≫ (ρ_ x.left).hom
        simp }
  braided := fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm

/-- The target of morphisms is a symmetric monoidal functor. -/
abbrev rightBraided : (Arrow.rightFunc (C := G)).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun x y z => by
        show 𝟙 (x.right ⊗ y.right) ▷ z.right ≫ 𝟙 ((x.right ⊗ y.right) ⊗ z.right) ≫
          (α_ x.right y.right z.right).hom = (α_ x.right y.right z.right).hom ≫
            x.right ◁ 𝟙 (y.right ⊗ z.right) ≫ 𝟙 (x.right ⊗ y.right ⊗ z.right)
        simp
      left_unitality := fun x => by
        show (λ_ x.right).hom = 𝟙 (𝟙_ G) ▷ x.right ≫ 𝟙 (𝟙_ G ⊗ x.right) ≫ (λ_ x.right).hom
        simp
      right_unitality := fun x => by
        show (ρ_ x.right).hom = x.right ◁ 𝟙 (𝟙_ G) ≫ 𝟙 (x.right ⊗ 𝟙_ G) ≫ (ρ_ x.right).hom
        simp }
  braided := fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm

variable {X : Type*} [Category X]

/-- A natural transformation of functors to `G` as a functor to the morphisms of `G`. -/
@[simps]
def toArrow {F H : X ⥤ G} (α : F ⟶ H) : X ⥤ Arrow G where
  obj x := Arrow.mk (α.app x)
  map m := Arrow.homMk (F.map m) (H.map m) (α.naturality m)

/-- The functor of a monoidal natural transformation is symmetric monoidal. -/
abbrev toArrowBraided [MonoidalCategory X] [SymmetricCategory X] {F H : X ⥤ G} [F.Braided]
    [H.Braided] (α : F ⟶ H) [NatTrans.IsMonoidal α] : (toArrow α).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Arrow.isoMk (εIso F) (εIso H)
        ((NatTrans.IsMonoidal.unit (τ := α)).trans (Category.id_comp _).symm)
      μIso := fun x y => Arrow.isoMk (μIso F x y) (μIso H x y)
        (NatTrans.IsMonoidal.tensor (τ := α) x y)
      μIso_hom_natural_left := fun f x =>
        Arrow.hom_ext _ _ (μ_natural_left F f x) (μ_natural_left H f x)
      μIso_hom_natural_right := fun x f =>
        Arrow.hom_ext _ _ (μ_natural_right F x f) (μ_natural_right H x f)
      associativity := fun x y z =>
        Arrow.hom_ext _ _ (associativity F x y z) (associativity H x y z)
      left_unitality := fun x => Arrow.hom_ext _ _ (left_unitality F x) (left_unitality H x)
      right_unitality := fun x => Arrow.hom_ext _ _ (right_unitality F x) (right_unitality H x) }
  braided := fun x y => Arrow.hom_ext _ _ (Functor.LaxBraided.braided (F := F) x y)
    (Functor.LaxBraided.braided (F := H) x y)

end FurtherNotions.ArrowMonoidal
