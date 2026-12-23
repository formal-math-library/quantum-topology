/-
Sheeted objects of a braided category and their half-braidings.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Sheeted objects

A pair `p = (bot, top)` of objects of a braided category stands for strings in the two sheets of
a thickened surface; `(tensor C).obj p = bot ⊗ top` is its underlying object and the tensorator
of `tensor C` passes the top strings over the bottom strings of a later factor.  A sheeted object
passes any object, its top part over and its bottom part under it.  This half-braiding is natural,
multiplicative, compatible with the tensorator, and on a sheeted object it is the crossing in
which the earlier strings are over in the top sheet and under in the bottom one.

## Main definitions and results

* `LatticeConjectures.Modular.half`: the half-braiding of a sheeted object.
* `LatticeConjectures.Modular.crossing`: the crossing of two sheeted objects.
* `LatticeConjectures.Modular.half_naturality`, `half_naturality_left`, `half_tensor`,
  `half_μ`, `μ_map_crossing`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LatticeConjectures.Modular

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The half-braiding of a sheeted object `p` with an object `a`: the top part passes over `a`,
the bottom part under it. -/
def half (p : C × C) (a : C) : (tensor C).obj p ⊗ a ≅ a ⊗ (tensor C).obj p :=
  α_ p.1 p.2 a ≪≫ whiskerLeftIso p.1 (β_ p.2 a) ≪≫ (α_ p.1 a p.2).symm ≪≫
    whiskerRightIso (β_ a p.1).symm p.2 ≪≫ α_ a p.1 p.2

/-- The crossing of two sheeted objects: the left one passes under in the bottom sheet and over
in the top sheet. -/
def crossing (p q : C × C) : p ⊗ q ≅ q ⊗ p :=
  (β_ q.1 p.1).symm.prod (β_ p.2 q.2)

/-- The half-braiding is natural in the object that is passed. -/
@[reassoc]
theorem half_naturality (p : C × C) {a b : C} (f : a ⟶ b) :
    (tensor C).obj p ◁ f ≫ (half p b).hom = (half p a).hom ≫ f ▷ (tensor C).obj p := by
  obtain ⟨p₁, p₂⟩ := p
  simp only [half, tensor_obj, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ p₁ ◁ (p₂ ◁ f ≫ (β_ p₂ b).hom) ⊗≫ (β_ b p₁).inv ▷ p₂ ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ p₁ ◁ (β_ p₂ a).hom ⊗≫ (p₁ ◁ f ≫ (β_ b p₁).inv) ▷ p₂ ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_naturality_right]; monoidal
    _ = _ := by rw [BraidedCategory.braiding_inv_naturality_right]; monoidal

/-- The half-braiding is natural in the sheeted object. -/
@[reassoc]
theorem half_naturality_left {p q : C × C} (f : p ⟶ q) (a : C) :
    (tensor C).map f ▷ a ≫ (half q a).hom = (half p a).hom ≫ a ◁ (tensor C).map f := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  obtain ⟨f₁, f₂⟩ := f
  dsimp only at f₁ f₂
  simp only [half, tensor_obj, tensor_map, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    whiskerRightIso_hom, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ f₁ ▷ (p₂ ⊗ a) ⊗≫ q₁ ◁ (f₂ ▷ a ≫ (β_ q₂ a).hom) ⊗≫
        (β_ a q₁).inv ▷ q₂ ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (f₁ ▷ (p₂ ⊗ a) ≫ q₁ ◁ (β_ p₂ a).hom) ⊗≫
        ((q₁ ⊗ a) ◁ f₂ ≫ (β_ a q₁).inv ▷ q₂) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ p₁ ◁ (β_ p₂ a).hom ⊗≫ f₁ ▷ (a ⊗ p₂) ⊗≫
        ((q₁ ⊗ a) ◁ f₂ ≫ (β_ a q₁).inv ▷ q₂) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange f₁]; monoidal
    _ = 𝟙 _ ⊗≫ p₁ ◁ (β_ p₂ a).hom ⊗≫ (f₁ ▷ a ≫ (β_ a q₁).inv) ▷ p₂ ⊗≫
        (a ⊗ q₁) ◁ f₂ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [BraidedCategory.braiding_inv_naturality_left]; monoidal

/-- The half-braiding with a product passes the factors one after another. -/
theorem half_tensor (p : C × C) (a b : C) :
    (half p (a ⊗ b)).hom =
      (α_ _ a b).inv ≫ (half p a).hom ▷ b ≫ (α_ a _ b).hom ≫ a ◁ (half p b).hom ≫
        (α_ a b _).inv := by
  obtain ⟨p₁, p₂⟩ := p
  simp only [half, tensor_obj, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    whiskerRightIso_hom, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_left_inv]
  calc
    _ = 𝟙 _ ⊗≫ p₁ ◁ (β_ p₂ a).hom ▷ b ⊗≫
        ((p₁ ⊗ a) ◁ (β_ p₂ b).hom ≫ (β_ a p₁).inv ▷ (b ⊗ p₂)) ⊗≫
          a ◁ (β_ b p₁).inv ▷ p₂ ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The half-braiding with the unit object is the unitors. -/
theorem half_unit (p : C × C) :
    (half p (𝟙_ C)).hom = (ρ_ _).hom ≫ (λ_ _).inv := by
  obtain ⟨p₁, p₂⟩ := p
  simp only [half, tensor_obj, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    whiskerRightIso_hom, braiding_tensorUnit_right, braiding_inv_tensorUnit_left]
  monoidal

/-- The empty sheeted object passes every object trivially. -/
theorem half_tensorUnit (a : C) :
    ε (tensor C) ▷ a ≫ (half (𝟙_ (C × C)) a).hom =
      (λ_ a).hom ≫ (ρ_ a).inv ≫ a ◁ ε (tensor C) := by
  simp only [half, tensor_ε, prodMonoidal_tensorUnit, tensor_obj, Iso.trans_hom,
    whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom, braiding_tensorUnit_left,
    braiding_inv_tensorUnit_right]
  monoidal

/-- The tensorator passes an object as its two factors do. -/
@[reassoc]
theorem half_μ (p q : C × C) (a : C) :
    μ (tensor C) p q ▷ a ≫ (half (p ⊗ q) a).hom =
      (α_ _ _ a).hom ≫ (tensor C).obj p ◁ (half q a).hom ≫ (α_ _ a _).inv ≫
        (half p a).hom ▷ (tensor C).obj q ≫ (α_ a _ _).hom ≫ a ◁ μ (tensor C) p q := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  simp only [half, tensor_μ, tensorμ, prodMonoidal_tensorObj, tensor_obj, Iso.trans_hom,
    whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom,
    BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_inv]
  calc
    _ = 𝟙 _ ⊗≫ p₁ ◁ ((β_ p₂ q₁).hom ▷ (q₂ ⊗ a) ≫ (q₁ ⊗ p₂) ◁ (β_ q₂ a).hom) ⊗≫
        p₁ ◁ q₁ ◁ (β_ p₂ a).hom ▷ q₂ ⊗≫
          p₁ ◁ (β_ a q₁).inv ▷ (p₂ ⊗ q₂) ⊗≫
            (β_ a p₁).inv ▷ (q₁ ⊗ p₂ ⊗ q₂) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (p₁ ⊗ p₂ ⊗ q₁) ◁ (β_ q₂ a).hom ⊗≫
        p₁ ◁ ((α_ p₂ q₁ a).inv ≫ (β_ p₂ q₁).hom ▷ a ≫ (α_ q₁ p₂ a).hom ≫
            q₁ ◁ (β_ p₂ a).hom ≫ (α_ q₁ a p₂).inv ≫ (β_ a q₁).inv ▷ p₂) ▷ q₂ ⊗≫
          (β_ a p₁).inv ▷ (q₁ ⊗ p₂ ⊗ q₂) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (p₁ ⊗ p₂ ⊗ q₁) ◁ (β_ q₂ a).hom ⊗≫
        p₁ ◁ (p₂ ◁ (β_ a q₁).inv ≫ (β_ p₂ (a ⊗ q₁)).hom) ▷ q₂ ⊗≫
          (β_ a p₁).inv ▷ (q₁ ⊗ p₂ ⊗ q₂) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_naturality_right,
        BraidedCategory.braiding_tensor_right_hom p₂ q₁ a]
      monoidal
    _ = 𝟙 _ ⊗≫ (p₁ ⊗ p₂ ⊗ q₁) ◁ (β_ q₂ a).hom ⊗≫
        (p₁ ⊗ p₂) ◁ (β_ a q₁).inv ▷ q₂ ⊗≫ p₁ ◁ (β_ p₂ a).hom ▷ (q₁ ⊗ q₂) ⊗≫
          ((p₁ ⊗ a) ◁ (β_ p₂ q₁).hom ▷ q₂ ≫ (β_ a p₁).inv ▷ ((q₁ ⊗ p₂) ⊗ q₂)) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_right_hom p₂ a q₁]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The crossing of two sheeted objects is the half-braiding of the first with the second. -/
@[reassoc]
theorem μ_map_crossing (p q : C × C) :
    μ (tensor C) p q ≫ (tensor C).map (crossing p q).hom =
      (half p ((tensor C).obj q)).hom ≫ μ (tensor C) q p := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  simp only [half, crossing, tensor_μ, tensorμ, prodMonoidal_tensorObj, tensor_obj, tensor_map,
    Iso.prod_hom,
    Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom, tensorHom_def,
    BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_inv]
  symm
  calc
    _ = 𝟙 _ ⊗≫ p₁ ◁ (β_ p₂ q₁).hom ▷ q₂ ⊗≫
        ((p₁ ⊗ q₁) ◁ (β_ p₂ q₂).hom ≫ (β_ q₁ p₁).inv ▷ (q₂ ⊗ p₂)) ⊗≫
          q₁ ◁ ((β_ q₂ p₁).inv ≫ (β_ q₂ p₁).hom) ▷ p₂ ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [Iso.inv_hom_id, whisker_exchange]; monoidal

end LatticeConjectures.Modular
