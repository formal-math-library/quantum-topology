import Canon.Lemmas.HigherFusion.Suspension.SplitByPoint
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Two anticommuting square roots of the unit

Let two morphisms `a b : f ⟶ A` from an object with `f ⊗ f ≅ 𝟙` into an algebra square to the
unit and anticommute, and let them and their product span `A` together with the unit. With `I`
a square root of `-1`, half of the unit plus `I` times the product `a b` is an idempotent point
with scalar corner through which the unit is a product, as in a two by two matrix algebra.

## Main results

* `HigherFusion.exists_point_of_anticommuting`: the idempotent point, its corner and the
  decomposition of the unit.
-/

universe v u w

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace HigherFusion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C] {A : C} [MonObj A]

/-- Acting from the left is linear in the point. -/
theorem leftPoint_add_smul (p q : 𝟙_ C ⟶ A) (t : k) :
    Bimod.leftPoint μ (p + t • q) = Bimod.leftPoint μ p + t • Bimod.leftPoint μ q := by
  simp [Bimod.leftPoint, MonoidalPreadditive.add_whiskerRight]

/-- Acting from the right is linear in the point. -/
theorem rightPoint_add_smul (p q : 𝟙_ C ⟶ A) (t : k) :
    Bimod.rightPoint μ (p + t • q) = Bimod.rightPoint μ p + t • Bimod.rightPoint μ q := by
  simp [Bimod.rightPoint, MonoidalPreadditive.whiskerLeft_add]

/-- Acting from the left on a product acts on its first factor. -/
theorem pairProd_comp_leftPoint {X Y : C} (x : X ⟶ A) (y : Y ⟶ A) (p : 𝟙_ C ⟶ A) :
    pairProd x y ≫ Bimod.leftPoint μ p = pairProd (x ≫ Bimod.leftPoint μ p) y := by
  rw [pairProd, Category.assoc, Bimod.comp_leftPoint (MonObj.mul_assoc A), ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rfl

/-- Acting from the right on a product acts on its second factor. -/
theorem pairProd_comp_rightPoint {X Y : C} (x : X ⟶ A) (y : Y ⟶ A) (p : 𝟙_ C ⟶ A) :
    pairProd x y ≫ Bimod.rightPoint μ p = pairProd x (y ≫ Bimod.rightPoint μ p) := by
  rw [pairProd, Category.assoc, Bimod.comp_rightPoint (by rw [MonObj.mul_assoc,
    Iso.inv_hom_id_assoc]), ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rfl

/-- **Two anticommuting square roots of the unit give an idempotent point with scalar corner.** -/
theorem exists_point_of_anticommuting (I : k) (hI : I * I = -1) (h2 : (2 : k) ≠ 0) {f : C}
    (φ : f ⊗ f ≅ 𝟙_ C)
    (hφ : φ.hom ▷ f ≫ (λ_ f).hom = (α_ f f f).hom ≫ f ◁ φ.hom ≫ (ρ_ f).hom)
    (a b : f ⟶ A) (haa : pairProd a a = φ.hom ≫ η[A]) (hbb : pairProd b b = φ.hom ≫ η[A])
    (hba : pairProd b a = -pairProd a b)
    (hspan : ∀ {Z : C} (g g' : A ⟶ Z), η[A] ≫ g = η[A] ≫ g' → a ≫ g = a ≫ g' → b ≫ g = b ≫ g' →
      pairProd a b ≫ g = pairProd a b ≫ g' → g = g')
    (c : A ⟶ 𝟙_ C) (hc₁ : η[A] ≫ c = 𝟙 _) (hca : a ≫ c = 0) (hcb : b ≫ c = 0)
    (hcab : pairProd a b ≫ c = (-I) • φ.hom) :
    ∃ e : 𝟙_ C ⟶ A, (λ_ (𝟙_ C)).inv ≫ pairProd e e = e ∧
      Bimod.leftPoint μ e ≫ Bimod.rightPoint μ e = c ≫ e ∧ e ≫ c = 𝟙 _ ∧
      ∃ d : 𝟙_ C ⟶ A ⊗ A,
        d ≫ pairProd (Bimod.rightPoint μ e) (Bimod.leftPoint μ e) = η[A] := by
  let j : 𝟙_ C ⟶ A := φ.inv ≫ pairProd a b
  have hab : pairProd a b = φ.hom ≫ j := (φ.hom_inv_id_assoc _).symm
  have hnegl : ∀ {X Y : C} (x : X ⟶ A) (y : Y ⟶ A), pairProd (-x) y = -pairProd x y := by
    intro X Y x y
    have h : (-x) ▷ Y = -(x ▷ Y) := (tensorRight Y).map_neg
    simp [pairProd, MonoidalCategory.tensorHom_def, h]
  have hnegr : ∀ {X Y : C} (x : X ⟶ A) (y : Y ⟶ A), pairProd x (-y) = -pairProd x y := by
    intro X Y x y
    have h : A ◁ (-y) = -(A ◁ y) := (tensorLeft A).map_neg
    simp [pairProd, MonoidalCategory.tensorHom_def, h]
  have hψl : ∀ {X : C} (x : X ⟶ A), pairProd j x = (φ.inv ⊗ₘ 𝟙 X) ≫ pairProd (pairProd a b) x :=
    fun x => by rw [comp_pairProd, Category.id_comp]
  have hψr : ∀ {X : C} (x : X ⟶ A), pairProd x j = (𝟙 X ⊗ₘ φ.inv) ≫ pairProd x (pairProd a b) :=
    fun x => by rw [comp_pairProd, Category.id_comp]
  have hφl : ∀ x : f ⟶ A, pairProd (φ.hom ≫ η[A]) x = φ.hom ▷ f ≫ (λ_ f).hom ≫ x := fun x => by
    rw [← pairProd_one_left, ← tensorHom_id, comp_pairProd, Category.id_comp]
  have hφr : ∀ x : f ⟶ A, pairProd x (φ.hom ≫ η[A]) = f ◁ φ.hom ≫ (ρ_ f).hom ≫ x := fun x => by
    rw [← pairProd_one_right, ← id_tensorHom, comp_pairProd, Category.id_comp]
  have aL : a ≫ Bimod.leftPoint μ j = -b := by
    rw [comp_leftPoint_eq, hψl, pairProd_assoc, hba, hnegr]
    simp only [Preadditive.comp_neg]
    congr 1
    have h : pairProd a (pairProd a b) = (α_ f f f).inv ≫ φ.hom ▷ f ≫ (λ_ f).hom ≫ b := by
      rw [← hφl, ← haa, pairProd_assoc, Iso.inv_hom_id_assoc]
    rw [h, Iso.hom_inv_id_assoc, tensorHom_id, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc]
  have aR : a ≫ Bimod.rightPoint μ j = b := by
    have h : pairProd a (pairProd a b) = (α_ f f f).inv ≫ φ.hom ▷ f ≫ (λ_ f).hom ≫ b := by
      rw [← hφl, ← haa, pairProd_assoc, Iso.inv_hom_id_assoc]
    rw [comp_rightPoint_eq, hψr, h, reassoc_of% hφ, Iso.inv_hom_id_assoc, id_tensorHom,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id_assoc]
  have bL : b ≫ Bimod.leftPoint μ j = a := by
    rw [comp_leftPoint_eq, hψl, pairProd_assoc, hbb, hφr, ← reassoc_of% hφ, tensorHom_id,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id_assoc]
  have bR : b ≫ Bimod.rightPoint μ j = -a := by
    have h : pairProd b (pairProd a b) = -(f ◁ φ.hom ≫ (ρ_ f).hom ≫ a) := by
      rw [← hφr, ← hbb, ← cancel_epi (α_ f f f).hom, ← pairProd_assoc, hba, hnegl,
        Preadditive.comp_neg, ← pairProd_assoc]
    rw [comp_rightPoint_eq, hψr, h, Preadditive.comp_neg, Preadditive.comp_neg, id_tensorHom,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id_assoc]
  have jL : j ≫ Bimod.leftPoint μ j = -η[A] := by
    change (φ.inv ≫ pairProd a b) ≫ _ = _
    rw [Category.assoc, pairProd_comp_leftPoint, aL, hnegl, hbb, Preadditive.comp_neg,
      Iso.inv_hom_id_assoc]
  have jR : j ≫ Bimod.rightPoint μ j = -η[A] := by
    change (φ.inv ≫ pairProd a b) ≫ _ = _
    rw [Category.assoc, pairProd_comp_rightPoint, bR, hnegr, haa, Preadditive.comp_neg,
      Iso.inv_hom_id_assoc]
  have ηL : η[A] ≫ Bimod.leftPoint μ j = j := by
    rw [comp_leftPoint_eq, pairProd_one_right, unitors_inv_equal, Iso.inv_hom_id_assoc]
  have ηR : η[A] ≫ Bimod.rightPoint μ j = j := by
    rw [comp_rightPoint_eq, pairProd_one_left, ← unitors_inv_equal, Iso.inv_hom_id_assoc]
  let e : 𝟙_ C ⟶ A := (2⁻¹ : k) • (η[A] + I • j)
  have hL : Bimod.leftPoint μ e = (2⁻¹ : k) • (𝟙 A + I • Bimod.leftPoint μ j) := by
    rw [← Bimod.leftPoint_one (MonObj.one_mul A), ← leftPoint_add_smul]
    simp [e, Bimod.leftPoint]
  have hR : Bimod.rightPoint μ e = (2⁻¹ : k) • (𝟙 A + I • Bimod.rightPoint μ j) := by
    rw [← Bimod.rightPoint_one (MonObj.mul_one A), ← rightPoint_add_smul]
    simp [e, Bimod.rightPoint]
  have hjc : j ≫ c = (-I) • 𝟙 _ := by
    change (φ.inv ≫ pairProd a b) ≫ c = _
    rw [Category.assoc, hcab, Linear.comp_smul, Iso.inv_hom_id]
  have hec : e ≫ c = 𝟙 _ := by
    simp only [e, Linear.smul_comp, Preadditive.add_comp, hc₁, hjc]
    match_scalars
    field_simp
    linear_combination -hI
  refine ⟨e, ?_, ?_, hec, ?_⟩
  · rw [← comp_leftPoint_eq, hL]
    simp only [e, Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp, Preadditive.comp_add,
      Category.comp_id, ηL, jL]
    match_scalars <;> field_simp <;> first | linear_combination hI | linear_combination -hI | ring
  · rw [hL, hR]
    refine hspan _ _ ?_ ?_ ?_ ?_
    all_goals
      simp only [reassoc_of% hc₁, reassoc_of% hca, reassoc_of% hcb, reassoc_of% hjc, hab,
        Category.assoc, Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp,
        Preadditive.comp_add, Preadditive.neg_comp, Preadditive.comp_neg, Category.comp_id,
        Category.id_comp, Limits.zero_comp, ηL, ηR, aL, aR, bL, bR, jL, jR,
        reassoc_of% ηL, reassoc_of% aL, reassoc_of% bL, reassoc_of% jL, e]
      match_scalars <;> field_simp <;>
        first | linear_combination hI | linear_combination -hI |
          linear_combination I * hI | linear_combination -I * hI | ring
  · refine ⟨(λ_ (𝟙_ C)).inv ≫ (e ⊗ₘ e) + φ.inv ≫ (a ⊗ₘ a), ?_⟩
    have heL : e ≫ Bimod.leftPoint μ e = e := by
      rw [hL]
      simp only [e, Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp,
        Preadditive.comp_add, Category.comp_id, ηL, jL]
      match_scalars <;> field_simp <;> first | linear_combination hI | linear_combination -hI | ring
    have heR : e ≫ Bimod.rightPoint μ e = e := by
      rw [hR]
      simp only [e, Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp,
        Preadditive.comp_add, Category.comp_id, ηR, jR]
      match_scalars <;> field_simp <;> first | linear_combination hI | linear_combination -hI | ring
    rw [Preadditive.add_comp, Category.assoc, Category.assoc, comp_pairProd, comp_pairProd, heL,
      heR, ← comp_leftPoint_eq, heL]
    rw [hL, hR]
    simp only [Linear.comp_smul, Preadditive.comp_add, Category.comp_id, aL, aR]
    have hη2 : φ.inv ≫ pairProd a a = η[A] := by rw [haa, Iso.inv_hom_id_assoc]
    simp only [pairProd, MonoidalCategory.tensorHom_def, MonoidalPreadditive.add_whiskerRight,
      MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, ← neg_one_smul k b, Preadditive.add_comp,
      Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul, Category.assoc] at hη2 hbb hba ⊢
    simp only [hη2, hbb, hba, Iso.inv_hom_id_assoc, Preadditive.comp_neg, e, j, pairProd,
      MonoidalCategory.tensorHom_def, Category.assoc]
    match_scalars <;> field_simp <;> first | linear_combination hI | linear_combination -hI | ring

end HigherFusion
