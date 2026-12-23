import Canon.Lemmas.IntegralTransform.KernelMap.Product

/-!
# The kernel of a product of families of points

A multiplicative kernel restricted along the pointwise product of two families of points is the
product of its restrictions, and translating by two families one after the other is translating
by their product. With `translate_kernelMap` this identifies the transform of an iterated Hecke
functor of a torus, translation by a weighted sum of Abel–Jacobi maps, with multiplication by
the exterior product of the restrictions.

* `IntegralTransform.kernel_pull_mul`: restriction along a product of families.
* `IntegralTransform.PushPull.translate_comp`: composites of translations.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite

noncomputable section

namespace IntegralTransform

variable {S : Type u₁} [Category.{v₁} S] [CartesianMonoidalCategory S]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]

/-- A multiplicative kernel restricted along a product of two families of points is the product
of its restrictions. -/
theorem kernel_pull_mul [BraidedCategory S] [BraidedCategory C] {F : Sᵒᵖ ⥤ C} [F.Braided]
    {W X Z : S} {m : X ⊗ X ⟶ X} {k : 𝟙_ C ⟶ F.obj (op (X ⊗ Z))}
    (hk : IsMultiplicativeKernel m k) (g g' : W ⟶ X) :
    k ≫ F.map ((lift g g' ≫ m) ▷ Z).op =
      mulObj (k ≫ F.map (g ▷ Z).op) (k ≫ F.map (g' ▷ Z).op) := by
  rw [comp_whiskerRight, op_comp, F.map_comp, reassoc_of% hk, ← F.map_comp, ← op_comp,
    kernelBox_pull]
  congr 4 <;> (apply CartesianMonoidalCategory.hom_ext <;> simp)

/-- Translating by two families of points one after the other is translating by their product,
for an associative law. -/
theorem PushPull.translate_comp {F : Sᵒᵖ ⥤ C} [F.Monoidal] (P : PushPull F) {W X : S}
    {m : X ⊗ X ⟶ X} (hm : m ▷ X ≫ m = (α_ X X X).hom ≫ X ◁ m ≫ m) (g g' : W ⟶ X) :
    P.push (lift (fst W X) (g ▷ X ≫ m)) ≫ P.push (lift (fst W X) (g' ▷ X ≫ m)) =
      P.push (lift (fst W X) ((lift g' g ≫ m) ▷ X ≫ m)) := by
  rw [← P.push_comp]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [Category.assoc, lift_snd, lift_snd, comp_whiskerRight, Category.assoc, hm]
    simp only [← Category.assoc]
    congr 1
    ext <;> simp
    have h : lift g' g ▷ X ≫ (α_ X X X).hom ≫ snd X (X ⊗ X) = g ▷ X := by ext <;> simp
    rw [reassoc_of% h]

end IntegralTransform
