import Canon.Lemmas.IntegralTransform.KernelMap.Multiplicative

/-!
# Multiplication by a fixed object

An object `a` of `F Y` acts on `F Y` by the pointwise product. The action commutes with
pullbacks, with exterior products and, by the projection formula, with pushforwards; composing
two actions is acting by the product. The map of a kernel is pullback, multiplication by the
kernel and pushforward.

* `IntegralTransform.mulBy`: the action, with its compatibilities.
* `IntegralTransform.PushPull.kernelMap_eq_mulBy`: the map of a kernel through the action.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite

noncomputable section

namespace IntegralTransform

variable {S : Type u₁} [Category.{v₁} S] [CartesianMonoidalCategory S]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]

section Monoidal

variable {F : Sᵒᵖ ⥤ C} [F.Monoidal]

/-- Multiplication on the right by an object `a` of `F Y`. -/
def mulBy {Y : S} (a : 𝟙_ C ⟶ F.obj (op Y)) : F.obj (op Y) ⟶ F.obj (op Y) :=
  (ρ_ (F.obj (op Y))).inv ≫ F.obj (op Y) ◁ a ≫ product F Y

/-- The pointwise product of two objects of `F Y`. -/
def mulObj {Y : S} (a b : 𝟙_ C ⟶ F.obj (op Y)) : 𝟙_ C ⟶ F.obj (op Y) :=
  a ≫ mulBy b

/-- Multiplication by the unit is the identity. -/
theorem mulBy_unit (Y : S) : mulBy ((point F).hom ≫ F.map (toUnit Y).op) = 𝟙 (F.obj (op Y)) := by
  rw [mulBy, product_unit, Iso.inv_hom_id]

/-- Multiplication commutes with pullback. -/
@[reassoc]
theorem mulBy_pull {X Y : S} (f : X ⟶ Y) (a : 𝟙_ C ⟶ F.obj (op Y)) :
    mulBy a ≫ F.map f.op = F.map f.op ≫ mulBy (a ≫ F.map f.op) := by
  simp only [mulBy, Category.assoc, product_pull, MonoidalCategory.tensorHom_def,
    whiskerLeft_comp]
  rw [rightUnitor_inv_naturality_assoc, whisker_exchange_assoc]

/-- The pointwise product is associative. -/
theorem product_assoc (Y : S) :
    product F Y ▷ F.obj (op Y) ≫ product F Y =
      (α_ _ _ _).hom ≫ F.obj (op Y) ◁ product F Y ≫ product F Y := by
  simp only [product, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [pull_box_right_assoc, pull_box_left_assoc]
  have h := box_assoc (F := F) Y Y Y
  rw [← cancel_epi (α_ (F.obj (op Y)) (F.obj (op Y)) (F.obj (op Y))).inv, ← reassoc_of% h,
    Iso.inv_hom_id_assoc]
  simp only [← F.map_comp, ← op_comp]
  congr 4
  ext <;> simp

/-- Composing two multiplications is multiplying by the product. -/
@[reassoc]
theorem mulBy_mulBy {Y : S} (a b : 𝟙_ C ⟶ F.obj (op Y)) :
    mulBy a ≫ mulBy b = mulBy (mulObj a b) := by
  simp only [mulBy, mulObj, Category.assoc, whiskerLeft_comp]
  rw [rightUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc,
    rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc (product F Y), product_assoc,
    associator_naturality_right_assoc]
  monoidal

/-- Multiplication by a pulled back object is compatible with exterior products. -/
@[reassoc]
theorem whiskerLeft_mulBy_box (W : S) {Y : S} (a : 𝟙_ C ⟶ F.obj (op Y)) :
    F.obj (op W) ◁ mulBy a ≫ (box F W Y).hom =
      (box F W Y).hom ≫ mulBy (a ≫ F.map (snd W Y).op) := by
  have h : F.obj (op W) ◁ product F Y ≫ (box F W Y).hom =
      (α_ _ _ _).inv ≫ (box F W Y).hom ▷ F.obj (op Y) ≫
        F.obj (op (W ⊗ Y)) ◁ F.map (snd W Y).op ≫ product F (W ⊗ Y) := by
    simp only [product, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [pull_box_left_assoc, pull_box_left, ← reassoc_of% box_assoc W Y Y]
    simp only [← F.map_comp, ← op_comp]
    congr 4
    ext <;> simp
  simp only [mulBy, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    rightUnitor_inv_naturality_assoc]
  simp only [rightUnitor_tensor_inv, Category.assoc]

namespace PushPull

variable (P : PushPull F)

/-- Multiplication commutes with pushforward: the projection formula. -/
@[reassoc]
theorem push_mulBy {X Y : S} (f : X ⟶ Y) (a : 𝟙_ C ⟶ F.obj (op Y)) :
    P.push f ≫ mulBy a = mulBy (a ≫ F.map f.op) ≫ P.push f := by
  simp only [mulBy, Category.assoc, whiskerLeft_comp]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, P.projection_right]

/-- The map of a kernel is pullback, multiplication and pushforward. -/
theorem kernelMap_eq_mulBy (X Z : S) (k : 𝟙_ C ⟶ F.obj (op (X ⊗ Z))) :
    P.kernelMap X Z k = F.map (fst X Z).op ≫ mulBy k ≫ P.push (snd X Z) := by
  simp only [kernelMap, transform_eq_product, mulBy, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]

end PushPull

end Monoidal

section Braided

variable [BraidedCategory S] [BraidedCategory C] {F : Sᵒᵖ ⥤ C} [F.Braided]

/-- The pointwise product is commutative. -/
theorem braiding_product (Y : S) :
    (β_ (F.obj (op Y)) (F.obj (op Y))).hom ≫ product F Y = product F Y := by
  have h := Functor.LaxBraided.braided (F := F) (op Y) (op Y)
  simp only [product, Functor.Monoidal.μIso_hom]
  rw [← reassoc_of% h, ← F.map_comp]
  congr 2
  apply Quiver.Hom.unop_inj
  simp only [unop_comp, Quiver.Hom.unop_op, unop_hom_braiding]
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- The product of two objects of `F Y` does not depend on the order. -/
theorem mulObj_comm {Y : S} (a b : 𝟙_ C ⟶ F.obj (op Y)) : mulObj a b = mulObj b a := by
  have h : ∀ x y : 𝟙_ C ⟶ F.obj (op Y),
      mulObj x y = (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y) ≫ product F Y := by
    intro x y
    rw [mulObj, mulBy, rightUnitor_inv_naturality_assoc, MonoidalCategory.tensorHom_def,
      Category.assoc, unitors_inv_equal]
  rw [h, h]
  conv_lhs => rw [← braiding_product Y]
  rw [BraidedCategory.braiding_naturality_assoc]
  simp [unitors_inv_equal]

/-- Multiplications commute. -/
theorem mulBy_comm {Y : S} (a b : 𝟙_ C ⟶ F.obj (op Y)) :
    mulBy a ≫ mulBy b = mulBy b ≫ mulBy a := by
  rw [mulBy_mulBy, mulBy_mulBy, mulObj_comm]

/-- An exterior product of two kernels pulls back to the product of their pullbacks. -/
theorem kernelBox_pull {X Z X' Z' Y : S} (k : 𝟙_ C ⟶ F.obj (op (X ⊗ Z)))
    (k' : 𝟙_ C ⟶ F.obj (op (X' ⊗ Z'))) (u : Y ⟶ (X ⊗ X') ⊗ (Z ⊗ Z')) :
    kernelBox k k' ≫ F.map u.op =
      mulObj (k ≫ F.map (u ≫ tensorμ X X' Z Z' ≫ fst _ _).op)
        (k' ≫ F.map (u ≫ tensorμ X X' Z Z' ≫ snd _ _).op) := by
  have h : ∀ x y : 𝟙_ C ⟶ F.obj (op Y),
      mulObj x y = (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y) ≫ product F Y := by
    intro x y
    rw [mulObj, mulBy, rightUnitor_inv_naturality_assoc, MonoidalCategory.tensorHom_def,
      Category.assoc, unitors_inv_equal]
  rw [h, kernelBox, ← tensorHom_comp_tensorHom]
  simp only [Category.assoc, product, MonoidalCategory.tensorHom_def]
  rw [pull_box_left_assoc, pull_box_right_assoc, ← F.map_comp, ← F.map_comp, ← F.map_comp,
    ← op_comp, ← op_comp, ← op_comp]
  congr 5
  apply Quiver.Hom.unop_inj
  simp only [Quiver.Hom.unop_op]
  ext <;> simp

end Braided

end IntegralTransform
