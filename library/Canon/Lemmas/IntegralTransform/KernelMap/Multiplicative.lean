import Canon.Lemmas.IntegralTransform.KernelMap.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Transforms of multiplicative kernels

Let `m : X ⊗ X ⟶ X` and let `k` be a kernel on `X ⊗ Z` which is multiplicative along `m`: its
pullback along `m ▷ Z` is the exterior square of `k` over `Z`, as for a Poincaré bundle. Then
the transform exchanges convolution along `m` with the product on `Z`; in particular acting by a
fixed object by convolution becomes multiplication by its transform. A trivialised restriction
to a point makes the transform send the pushforward of the unit to the unit, and a kernel whose
pushforward to `X` is the skyscraper at a point turns sections over `Z` into the fibre there.

* `IntegralTransform.PushPull.box_push_kernelMap`: convolution goes to the product.
* `IntegralTransform.PushPull.convolution_kernelMap`: convolution with one object.
* `IntegralTransform.PushPull.unit_kernelMap`: the unit.
* `IntegralTransform.PushPull.kernelMap_sections`: sections of a transform are a fibre.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite

noncomputable section

namespace IntegralTransform

variable {S : Type u₁} [Category.{v₁} S] [CartesianMonoidalCategory S]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]

section Braided

variable [BraidedCategory S] [BraidedCategory C] {F : Sᵒᵖ ⥤ C} [F.Braided] (P : PushPull F)

/-- A kernel is multiplicative along `m` when its pullback is its exterior square over `Z`. -/
def IsMultiplicativeKernel {X Z : S} (m : X ⊗ X ⟶ X) (k : 𝟙_ C ⟶ F.obj (op (X ⊗ Z))) : Prop :=
  k ≫ F.map (m ▷ Z).op = kernelBox k k ≫ F.map ((X ⊗ X) ◁ lift (𝟙 Z) (𝟙 Z)).op

namespace PushPull

/-- The transform of a multiplicative kernel sends convolution to the product. -/
theorem box_push_kernelMap {X Z : S} {m : X ⊗ X ⟶ X} {k : 𝟙_ C ⟶ F.obj (op (X ⊗ Z))}
    (hk : IsMultiplicativeKernel m k) :
    (box F X X).hom ≫ P.push m ≫ P.kernelMap X Z k =
      (P.kernelMap X Z k ⊗ₘ P.kernelMap X Z k) ≫ product F Z := by
  rw [product, reassoc_of% P.kernelMap_box, P.kernelMap_pull, P.push_kernelMap, hk]

/-- Acting on the left by convolution with a fixed object becomes multiplication by its
transform. -/
theorem convolution_kernelMap {X Z : S} {m : X ⊗ X ⟶ X} {k : 𝟙_ C ⟶ F.obj (op (X ⊗ Z))}
    (hk : IsMultiplicativeKernel m k) (a : 𝟙_ C ⟶ F.obj (op X)) :
    (λ_ (F.obj (op X))).inv ≫ a ▷ F.obj (op X) ≫ (box F X X).hom ≫ P.push m ≫
        P.kernelMap X Z k =
      P.kernelMap X Z k ≫ (λ_ (F.obj (op Z))).inv ≫ (a ≫ P.kernelMap X Z k) ▷ F.obj (op Z) ≫
        product F Z := by
  rw [P.box_push_kernelMap hk, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc, Category.assoc]

end PushPull

end Braided

variable {F : Sᵒᵖ ⥤ C} [F.Monoidal] (P : PushPull F)

/-- The pullback of the unit is a left unit of the product. -/
theorem unit_product (W : S) :
    ((point F).hom ≫ F.map (toUnit W).op) ▷ F.obj (op W) ≫ product F W =
      (λ_ (F.obj (op W))).hom := by
  rw [← box_point_left W]
  simp only [comp_whiskerRight, product, Category.assoc]
  rw [pull_box_right_assoc, ← F.map_comp, ← op_comp]
  congr 4
  ext; simp

/-- The pullback of the unit is a right unit of the product. -/
theorem product_unit (W : S) :
    F.obj (op W) ◁ ((point F).hom ≫ F.map (toUnit W).op) ≫ product F W =
      (ρ_ (F.obj (op W))).hom := by
  rw [← box_point_right W]
  simp only [MonoidalCategory.whiskerLeft_comp, product, Category.assoc]
  rw [pull_box_left_assoc, ← F.map_comp, ← op_comp]
  congr 4
  ext; simp

namespace PushPull

/-- A kernel trivialised at a point sends the skyscraper there to the unit. -/
theorem unit_kernelMap {X Z : S} (e : 𝟙_ S ⟶ X) (k : 𝟙_ C ⟶ F.obj (op (X ⊗ Z)))
    (hk : k ≫ F.map (e ▷ Z).op = (point F).hom ≫ F.map (toUnit (𝟙_ S ⊗ Z)).op) :
    (point F).hom ≫ P.push e ≫ P.kernelMap X Z k = (point F).hom ≫ F.map (toUnit Z).op := by
  rw [P.push_kernelMap, hk]
  simp only [kernelMap, transform_eq_product, whiskerLeft_comp, Category.assoc,
    rightUnitor_inv_naturality_assoc]
  have h : 𝟙_ C ◁ ((point F).hom ≫ F.map (toUnit (𝟙_ S ⊗ Z)).op) ≫
      ((point F).hom ≫ F.map (fst (𝟙_ S) Z).op) ▷ F.obj (op (𝟙_ S ⊗ Z)) ≫ product F (𝟙_ S ⊗ Z) =
      (λ_ (𝟙_ C)).hom ≫ (point F).hom ≫ F.map (toUnit (𝟙_ S ⊗ Z)).op := by
    rw [toUnit_unique (fst (𝟙_ S) Z) (toUnit _), unit_product, leftUnitor_naturality]
  rw [← whisker_exchange_assoc (point F).hom, ← whisker_exchange_assoc (point F).hom,
    ← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% h,
    show snd (𝟙_ S) Z = (λ_ Z).hom from (leftUnitor_hom Z).symm, P.push_iso, ← F.map_comp,
    ← op_comp,
    toUnit_unique ((λ_ Z).inv ≫ toUnit _) (toUnit Z), ← unitors_inv_equal,
    Iso.inv_hom_id_assoc]

/-- Sections of a transform are the pullback to a point when the kernel pushes forward to the
skyscraper at that point. -/
theorem kernelMap_sections {X Z : S} (e : 𝟙_ S ⟶ X) (k : 𝟙_ C ⟶ F.obj (op (X ⊗ Z)))
    (hk : k ≫ P.push (X ◁ toUnit Z) =
      (point F).hom ≫ P.push e ≫ F.map (ρ_ X).hom.op) :
    P.kernelMap X Z k ≫ P.push (toUnit Z) ≫ (point F).inv = F.map e.op ≫ (point F).inv := by
  rw [← Category.assoc, P.kernelMap_push, hk]
  simp only [kernelMap, transform_eq_product, whiskerLeft_comp, Category.assoc]
  have hρ : (fst X (𝟙_ S)) = (ρ_ X).hom := (rightUnitor_hom X).symm
  have hsnd : snd X (𝟙_ S) = toUnit (X ⊗ 𝟙_ S) := toUnit_unique _ _
  rw [hρ, hsnd, whisker_exchange_assoc, whisker_exchange_assoc]
  have hprod : F.map (ρ_ X).hom.op ▷ F.obj (op X) ≫ F.obj (op (X ⊗ 𝟙_ S)) ◁ F.map (ρ_ X).hom.op ≫
      product F (X ⊗ 𝟙_ S) = product F X ≫ F.map (ρ_ X).hom.op := by
    rw [product_pull, MonoidalCategory.tensorHom_def, Category.assoc]
  rw [← whisker_exchange_assoc (F.map (ρ_ X).hom.op) (P.push e), reassoc_of% hprod,
    show F.map (ρ_ X).hom.op = P.push (ρ_ X).inv from (P.push_iso (ρ_ X).symm).symm,
    ← reassoc_of% P.push_comp,
    toUnit_unique ((ρ_ X).inv ≫ toUnit (X ⊗ 𝟙_ S)) (toUnit X),
    reassoc_of% P.projection_left e, ← reassoc_of% P.push_comp,
    toUnit_unique (e ≫ toUnit X) (𝟙 (𝟙_ S)), P.push_id, Category.id_comp]
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
  congr 1
  have hu : F.obj (op (𝟙_ S)) ◁ (point F).hom ≫ product F (𝟙_ S) = (ρ_ _).hom := by
    rw [← product_unit (F := F) (𝟙_ S), toUnit_unique (toUnit (𝟙_ S)) (𝟙 _), op_id, F.map_id,
      Category.comp_id]
  rw [reassoc_of% hu, Iso.inv_hom_id_assoc]

end PushPull

end IntegralTransform
