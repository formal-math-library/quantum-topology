import Canon.Lemmas.IntegralTransform.KernelMap.Multiplicative

/-!
# The transform of a skyscraper

The map of a kernel sends the pushforward of the unit from a point to the restriction of the
kernel to that point, by base change and the projection formula, with no shift. For a Poincaré
kernel on the product of a stack of local systems and a Picard stack this computes the transform
of the skyscraper at a local system.

* `IntegralTransform.PushPull.point_kernelMap`: the transform of a skyscraper.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite

noncomputable section

namespace IntegralTransform

variable {S : Type u₁} [Category.{v₁} S] [CartesianMonoidalCategory S]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  {F : Sᵒᵖ ⥤ C} [F.Monoidal] (P : PushPull F)

namespace PushPull

/-- **The transform of a skyscraper is the restriction of the kernel.** -/
theorem point_kernelMap {X Z : S} (e : 𝟙_ S ⟶ X) (k : 𝟙_ C ⟶ F.obj (op (X ⊗ Z))) :
    (point F).hom ≫ P.push e ≫ P.kernelMap X Z k = k ≫ F.map ((λ_ Z).inv ≫ e ▷ Z).op := by
  rw [P.push_kernelMap, op_comp, F.map_comp, ← Category.assoc k]
  generalize k ≫ F.map (e ▷ Z).op = k'
  simp only [kernelMap, transform_eq_product, rightUnitor_inv_naturality_assoc]
  have h : 𝟙_ C ◁ k' ≫
      ((point F).hom ≫ F.map (fst (𝟙_ S) Z).op) ▷ F.obj (op (𝟙_ S ⊗ Z)) ≫ product F (𝟙_ S ⊗ Z) =
      (λ_ (𝟙_ C)).hom ≫ k' := by
    rw [toUnit_unique (fst (𝟙_ S) Z) (toUnit _), unit_product, leftUnitor_naturality]
  rw [← whisker_exchange_assoc (point F).hom, ← comp_whiskerRight_assoc, reassoc_of% h,
    show snd (𝟙_ S) Z = (λ_ Z).hom from (leftUnitor_hom Z).symm, P.push_iso, ← unitors_inv_equal,
    Iso.inv_hom_id_assoc]

end PushPull

end IntegralTransform
