import Canon.HigherFusion.FusionTwo.Classification.EndUnit
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Words
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.GrayCat

/-!
# Products of squares with identities in a linear Gray category

The products of 1- and 2-morphisms of a linear Gray category in terms of its tensor products with
objects and its interchange, for squares one of which is made of identities.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells
open GrayCategories (toBox arr boxMap cell_eq_iff)

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l : ι}

theorem cell_boxMap {a a' : D.hom i j} {b b' : D.hom j l} {f f' : a ⟶ a'} {g g' : b ⟶ b'}
    (α : f ⟶ f') (β : g ⟶ g') : cell (boxMap D α β) =
      right (((D.left a').map b b').obj g) (tensorRight D b (cell α)) *
        left (((D.right b).map a a').obj f') (tensorLeft D a' (cell β)) := by
  rw [mapFun_cell, mapFun_cell, right_cell, left_cell]
  exact cell_comp _ _

theorem arr_left_unit {a b : D.hom i j} (f : a ⟶ b) :
    arr (((D.left (D.unit i)).map a b).obj f) = arr f := by
  have h := GrayCategories.cell_functor (D.unit_tensor a) (D.unit_tensor b) (D.left_unit a b) (𝟙 f)
  rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h

theorem arr_right_unit {a b : D.hom i j} (f : a ⟶ b) :
    arr (((D.right (D.unit j)).map a b).obj f) = arr f := by
  have h := GrayCategories.cell_functor (D.tensor_unit a) (D.tensor_unit b) (D.right_unit a b) (𝟙 f)
  rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h

theorem boxInv_toBox {a a' : D.hom i j} {b b' : D.hom j l} (f : a ⟶ a') (g : b ⟶ b') :
    boxInv (toBox D) (𝟙 a) g f (𝟙 b') = cross D f g :=
  (cell_of_cell (GrayCategories.cell_boxComp_interchange f g)).symm

theorem boxComp_toBox {a a' : D.hom i j} {b b' : D.hom j l} (f : a ⟶ a') (g : b ⟶ b') :
    boxComp (toBox D) (𝟙 a) g f (𝟙 b') = crossInv D f g :=
  left_inv_eq_right_inv (boxComp_boxInv (toBox D) (𝟙 a) g f (𝟙 b'))
    ((congrArg (· * crossInv D f g) (boxInv_toBox D f g)).trans (cross_mul_crossInv D f g))

/-- The product of a square between endomorphisms of the unit with a square between identities. -/
theorem boxSquare_toBox_left {x x' x₁ x₁' : D.hom i i} {y y' y₁ y₁' : D.hom i j} {f : x ⟶ x'}
    {f₁ : x₁ ⟶ x₁'} {s : x ⟶ x₁} {t : x' ⟶ x₁'} {g : y ⟶ y'} {g₁ : y₁ ⟶ y₁'} {s' : y ⟶ y₁}
    {t' : y' ⟶ y₁'} (α : f ≫ t ⟶ s ≫ f₁) (β : g ≫ t' ⟶ s' ≫ g₁) {z z' : D.EndUnit i}
    {a b : D.hom i j} {m : a ⟶ b} (hf : arr f = arr z) (hf₁ : arr f₁ = arr z')
    (hs : arr s = arr (𝟙 (D.unit i)))
    (ht : arr t = arr (𝟙 (D.unit i))) (hg : arr g = arr (𝟙 a)) (hg₁ : arr g₁ = arr (𝟙 b))
    (hs' : arr s' = arr m) (ht' : arr t' = arr m) (hβ : cell β = 1) :
    boxSquare (toBox D) α β = right m (tensorRight D a (cell α)) * cross D z' m := by
  obtain ⟨rfl, rfl, hf, -⟩ := cell_eq_iff.1 hf
  obtain ⟨rfl, rfl, hf₁, -⟩ := cell_eq_iff.1 hf₁
  obtain ⟨rfl, rfl, hg, -⟩ := cell_eq_iff.1 hg
  obtain ⟨rfl, rfl, hg₁, -⟩ := cell_eq_iff.1 hg₁
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hf₁
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hg₁
  obtain rfl := GrayCategories.dom_eq hs
  obtain rfl := GrayCategories.dom_eq ht
  obtain rfl := GrayCategories.dom_eq hs'
  obtain rfl := GrayCategories.dom_eq ht'
  have h : cell (boxMap D α β) = right t' (tensorRight D y' (cell α)) := by
    rw [cell_boxMap, hβ, map_one, map_one, mul_one, right_arr (arr_left_unit D _),
      Bicategory.Strict.id_comp]
  refine Eq.trans (b := (1 : Cells (D.hom i j)) * _) ?_ (one_mul _)
  exact congrArg₂ (· * ·) (boxComp_id_left (toBox D) _ _ _)
    (congrArg₂ (· * ·) h (boxInv_toBox D f₁ t'))

/-- The product of a square between identities with a square between endomorphisms of the unit. -/
theorem boxSquare_toBox_right {x x' x₁ x₁' : D.hom i j} {y y' y₁ y₁' : D.hom j j} {f : x ⟶ x'}
    {f₁ : x₁ ⟶ x₁'} {s : x ⟶ x₁} {t : x' ⟶ x₁'} {g : y ⟶ y'} {g₁ : y₁ ⟶ y₁'} {s' : y ⟶ y₁}
    {t' : y' ⟶ y₁'} (α : f ≫ t ⟶ s ≫ f₁) (β : g ≫ t' ⟶ s' ≫ g₁) {z z' : D.EndUnit j}
    {a b : D.hom i j} {m : a ⟶ b} (hg : arr g = arr z) (hg₁ : arr g₁ = arr z')
    (hs' : arr s' = arr (𝟙 (D.unit j)))
    (ht' : arr t' = arr (𝟙 (D.unit j))) (hf : arr f = arr (𝟙 a)) (hf₁ : arr f₁ = arr (𝟙 b))
    (hs : arr s = arr m) (ht : arr t = arr m) (hα : cell α = 1) :
    boxSquare (toBox D) α β = right m (tensorLeft D a (cell β)) * crossInv D m z' := by
  obtain ⟨rfl, rfl, hf, -⟩ := cell_eq_iff.1 hf
  obtain ⟨rfl, rfl, hf₁, -⟩ := cell_eq_iff.1 hf₁
  obtain ⟨rfl, rfl, hg, -⟩ := cell_eq_iff.1 hg
  obtain ⟨rfl, rfl, hg₁, -⟩ := cell_eq_iff.1 hg₁
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hf₁
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hg₁
  obtain rfl := GrayCategories.dom_eq hs
  obtain rfl := GrayCategories.dom_eq ht
  obtain rfl := GrayCategories.dom_eq hs'
  obtain rfl := GrayCategories.dom_eq ht'
  have h : cell (boxMap D α β) = left t (tensorLeft D x₁' (cell β)) := by
    rw [cell_boxMap, hα, map_one, map_one, one_mul, left_arr (arr_right_unit D _),
      Bicategory.Strict.comp_id]
  have h' := crossInv_natural_right D t ((ρ_ g).inv ≫ β ≫ (λ_ g₁).hom)
  rw [cell_comp, cell_comp, cell_rightUnitor_inv, cell_leftUnitor_hom, one_mul, mul_one,
    right_arr (arr_right_unit D t), left_arr (arr_right_unit D t)] at h'
  refine Eq.trans (b := crossInv D t g * (_ * 1)) ?_ ((congrArg _ (mul_one _)).trans h'.symm)
  exact congrArg₂ (· * ·) (boxComp_toBox D t g) (congrArg₂ (· * ·) h
    (GrayDiagram.boxInv_eq_one (toBox D) (boxComp_id_right (toBox D) _ _ _)))

end FurtherProofs.CoherentSections
