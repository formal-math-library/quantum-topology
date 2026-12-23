import Canon.Lemmas.IntegralTransform.Enveloping
import Canon.Lemmas.IntegralTransform.Kernel

/-!
# Maps given by kernels and their exterior products

A kernel `k` on `X ⊗ Z` gives a map `F X ⟶ F Z`. Pushing forward in the source is pulling the
kernel back, and the map of an exterior product of two kernels is the exterior product of the
two maps; in particular it is invertible when both maps are. A Fourier transform for a product
of copies of one space thus comes from the transform of one copy.

* `IntegralTransform.PushPull.kernelMap`: the map of a kernel.
* `IntegralTransform.PushPull.push_kernelMap`: pushforward in the source.
* `IntegralTransform.PushPull.kernelMap_box`: exterior products.
* `IntegralTransform.PushPull.isIso_kernelMap_box`: invertibility of a product transform.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite

noncomputable section

namespace IntegralTransform

variable {S : Type u₁} [Category.{v₁} S] [CartesianMonoidalCategory S]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  {F : Sᵒᵖ ⥤ C} [F.Monoidal] (P : PushPull F)

namespace PushPull

/-- The integral transform is pullback along the first projection, multiplication and
pushforward along the second projection. -/
theorem transform_eq_product (X Z : S) :
    P.transform X Z =
      F.map (fst X Z).op ▷ F.obj (op (X ⊗ Z)) ≫ product F (X ⊗ Z) ≫ P.push (snd X Z) := by
  simp only [transform, product, Category.assoc]
  rw [pull_box_right_assoc, ← F.map_comp_assoc, ← op_comp]
  congr 4
  ext <;> simp

/-- The map `F X ⟶ F Z` of a kernel on `X ⊗ Z`. -/
def kernelMap (X Z : S) (k : 𝟙_ C ⟶ F.obj (op (X ⊗ Z))) : F.obj (op X) ⟶ F.obj (op Z) :=
  (ρ_ (F.obj (op X))).inv ≫ F.obj (op X) ◁ k ≫ P.transform X Z

/-- Pushforward in the target is pushforward of the kernel. -/
theorem kernelMap_push {Z Z' : S} (X : S) (k : 𝟙_ C ⟶ F.obj (op (X ⊗ Z))) (g : Z ⟶ Z') :
    P.kernelMap X Z k ≫ P.push g = P.kernelMap X Z' (k ≫ P.push (X ◁ g)) := by
  simp only [kernelMap, Category.assoc, whiskerLeft_comp]
  rw [P.transform_push]

/-- Pullback in the target is pullback of the kernel. -/
theorem kernelMap_pull {Z Z' : S} (X : S) (k : 𝟙_ C ⟶ F.obj (op (X ⊗ Z'))) (g : Z ⟶ Z') :
    P.kernelMap X Z' k ≫ F.map g.op = P.kernelMap X Z (k ≫ F.map (X ◁ g).op) := by
  simp only [kernelMap, Category.assoc, whiskerLeft_comp]
  rw [P.transform_pull]

omit [Category.{v₂} C] [MonoidalCategory C] [F.Monoidal] in
/-- The projections and a product with a fixed factor form a cartesian square. -/
theorem isPullback_fst_whiskerRight {X X' : S} (f : X ⟶ X') (Z : S) :
    IsPullback (fst X Z) (f ▷ Z) f (fst X' Z) := by
  refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => lift s.fst (s.snd ≫ snd X' Z)) ?_ ?_ ?_⟩⟩
  · intro s; simp
  · intro s; ext <;> simp [s.condition]
  · intro s m hm hm'
    ext <;> simp [← hm, ← hm']

/-- Pushforward in the source is pullback of the kernel. -/
theorem push_kernelMap {X X' : S} (Z : S) (f : X ⟶ X') (k : 𝟙_ C ⟶ F.obj (op (X' ⊗ Z))) :
    P.push f ≫ P.kernelMap X' Z k = P.kernelMap X Z (k ≫ F.map (f ▷ Z).op) := by
  simp only [kernelMap, transform_eq_product, whiskerLeft_comp, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc,
    P.baseChange (isPullback_fst_whiskerRight f Z), comp_whiskerRight_assoc,
    reassoc_of% P.projection_right (f ▷ Z), ← P.push_comp, ← whisker_exchange_assoc]
  simp

end PushPull

section Braided

variable [BraidedCategory S] [BraidedCategory C] {F : Sᵒᵖ ⥤ C} [F.Braided] (P : PushPull F)

/-- The exterior product of two kernels, as a kernel on the products. -/
def kernelBox {X Z X' Z' : S} (k : 𝟙_ C ⟶ F.obj (op (X ⊗ Z)))
    (k' : 𝟙_ C ⟶ F.obj (op (X' ⊗ Z'))) : 𝟙_ C ⟶ F.obj (op ((X ⊗ X') ⊗ (Z ⊗ Z'))) :=
  (λ_ (𝟙_ C)).inv ≫ (k ⊗ₘ k') ≫ (box F (X ⊗ Z) (X' ⊗ Z')).hom ≫
    F.map (tensorμ X X' Z Z').op

omit [BraidedCategory S] [BraidedCategory C] [F.Braided] in
/-- Pushforward is compatible with exterior products in both variables. -/
theorem PushPull.push_tensor_box {F : Sᵒᵖ ⥤ C} [F.Monoidal] (P : PushPull F) {X Z X' Z' : S}
    (f : X ⟶ Z) (g : X' ⟶ Z') :
    (P.push f ⊗ₘ P.push g) ≫ (box F Z Z').hom = (box F X X').hom ≫ P.push (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def f g, P.push_comp, MonoidalCategory.tensorHom_def,
    Category.assoc, P.push_box_left g Z, reassoc_of% P.push_box_right f X']

/-- The map of an exterior product of kernels is the exterior product of the maps. -/
theorem PushPull.kernelMap_box {X Z X' Z' : S} (k : 𝟙_ C ⟶ F.obj (op (X ⊗ Z)))
    (k' : 𝟙_ C ⟶ F.obj (op (X' ⊗ Z'))) :
    (P.kernelMap X Z k ⊗ₘ P.kernelMap X' Z' k') ≫ (box F Z Z').hom =
      (box F X X').hom ≫ P.kernelMap (X ⊗ X') (Z ⊗ Z') (kernelBox k k') := by
  let e : (X ⊗ X') ⊗ (Z ⊗ Z') ≅ (X ⊗ Z) ⊗ (X' ⊗ Z') :=
    ⟨tensorμ X X' Z Z', tensorδ X X' Z Z', tensorμ_tensorδ X X' Z Z', tensorδ_tensorμ X X' Z Z'⟩
  have hsnd : P.push (snd X Z ⊗ₘ snd X' Z') =
      F.map e.hom.op ≫ P.push (snd (X ⊗ X') (Z ⊗ Z')) := by
    have he : F.map e.hom.op = P.push e.inv := (P.push_iso e.symm).symm
    rw [he, ← P.push_comp]
    congr 1
    rw [Iso.eq_inv_comp]
    ext <;> simp [e]
  have hfst : (box F X X').hom ≫ F.map (fst (X ⊗ X') (Z ⊗ Z')).op =
      (F.map (fst X Z).op ⊗ₘ F.map (fst X' Z').op) ≫ (box F _ _).hom ≫ F.map e.hom.op := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, pull_box_left_assoc,
      pull_box_right_assoc, ← F.map_comp, ← F.map_comp]
    congr 2
    apply Quiver.Hom.unop_inj
    simp only [unop_comp, Quiver.Hom.unop_op]
    ext <;> simp [e]
  have : ∀ W X Y Z : C, IsIso (tensorμ W X Y Z) := fun W X Y Z =>
    ⟨tensorδ W X Y Z, tensorμ_tensorδ W X Y Z, tensorδ_tensorμ W X Y Z⟩
  have hprod : (product F (X ⊗ Z) ⊗ₘ product F (X' ⊗ Z')) ≫ (box F _ _).hom =
      tensorδ _ _ _ _ ≫ ((box F _ _).hom ⊗ₘ (box F _ _).hom) ≫ product F _ := by
    rw [← product_box (F := F) (X ⊗ Z) (X' ⊗ Z'), tensorδ_tensorμ_assoc]
  have hδ : ∀ {A A' B B' D D' E E' : C} (a : A ⟶ D) (b : B ⟶ E) (c : A' ⟶ D') (d : B' ⟶ E'),
      ((a ⊗ₘ b) ⊗ₘ (c ⊗ₘ d)) ≫ tensorδ D D' E E' =
        tensorδ A A' B B' ≫ ((a ⊗ₘ c) ⊗ₘ (b ⊗ₘ d)) := by
    intro A A' B B' D D' E E' a b c d
    rw [← cancel_mono (tensorμ D D' E E'), Category.assoc, Category.assoc, tensorδ_tensorμ,
      tensorμ_natural a c b d, tensorδ_tensorμ_assoc, Category.comp_id]
  have hρ : ∀ A A' : C, ((ρ_ A).inv ⊗ₘ (ρ_ A').inv) ≫ tensorδ A A' (𝟙_ C) (𝟙_ C) =
      (ρ_ (A ⊗ A')).inv ≫ (A ⊗ A') ◁ (λ_ (𝟙_ C)).inv := by
    intro A A'
    rw [← cancel_mono (tensorμ A A' (𝟙_ C) (𝟙_ C)), Category.assoc, Category.assoc,
      tensorδ_tensorμ, Category.comp_id, ← cancel_mono ((ρ_ A).hom ⊗ₘ (ρ_ A').hom),
      Category.assoc, Category.assoc, ← tensor_right_unitality A A']
    simp
  calc (P.kernelMap X Z k ⊗ₘ P.kernelMap X' Z' k') ≫ (box F Z Z').hom
      = ((ρ_ (F.obj (op X))).inv ⊗ₘ (ρ_ (F.obj (op X'))).inv) ≫ ((F.map (fst X Z).op ⊗ₘ k) ⊗ₘ
          (F.map (fst X' Z').op ⊗ₘ k')) ≫ ((product F (X ⊗ Z) ⊗ₘ product F (X' ⊗ Z')) ≫
          (box F _ _).hom) ≫ F.map e.hom.op ≫ P.push (snd (X ⊗ X') (Z ⊗ Z')) := by
        rw [Category.assoc, ← hsnd, ← P.push_tensor_box]
        simp only [tensorHom_comp_tensorHom_assoc, kernelMap, transform_eq_product]
        congr 2 <;>
        simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          Category.id_comp, Category.comp_id]
    _ = (ρ_ (F.obj (op X) ⊗ F.obj (op X'))).inv ≫ (F.obj (op X) ⊗ F.obj (op X')) ◁ (λ_ (𝟙_ C)).inv ≫
          (((F.map (fst X Z).op ⊗ₘ F.map (fst X' Z').op) ≫ (box F _ _).hom ≫ F.map e.hom.op) ⊗ₘ
          ((k ⊗ₘ k') ≫ (box F _ _).hom ≫ F.map e.hom.op)) ≫ product F _ ≫
          P.push (snd (X ⊗ X') (Z ⊗ Z')) := by
        rw [hprod]
        simp only [Category.assoc]
        rw [reassoc_of% hδ, reassoc_of% hρ, reassoc_of% product_pull e.hom]
        simp only [tensorHom_comp_tensorHom_assoc]
    _ = (box F X X').hom ≫ P.kernelMap (X ⊗ X') (Z ⊗ Z') (kernelBox k k') := by
        rw [← hfst]
        simp only [kernelMap, transform_eq_product, kernelBox]
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
        simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          Category.id_comp, Category.comp_id, e]

/-- The transform of a product kernel is invertible when both transforms are. -/
theorem PushPull.isIso_kernelMap_box {X Z X' Z' : S} (k : 𝟙_ C ⟶ F.obj (op (X ⊗ Z)))
    (k' : 𝟙_ C ⟶ F.obj (op (X' ⊗ Z'))) [IsIso (P.kernelMap X Z k)]
    [IsIso (P.kernelMap X' Z' k')] :
    IsIso (P.kernelMap (X ⊗ X') (Z ⊗ Z') (kernelBox k k')) := by
  have h : P.kernelMap (X ⊗ X') (Z ⊗ Z') (kernelBox k k') =
      (box F X X').inv ≫ (P.kernelMap X Z k ⊗ₘ P.kernelMap X' Z' k') ≫ (box F Z Z').hom := by
    rw [P.kernelMap_box, Iso.inv_hom_id_assoc]
  rw [h]
  infer_instance

end Braided

end IntegralTransform
