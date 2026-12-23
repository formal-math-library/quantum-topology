import Canon.Lemmas.IntegralTransform.KernelMap.Translation

/-!
# Products of multiplicative kernels

An exterior product of two multiplicative kernels is multiplicative along the product of the two
laws, and is trivialised at the product of the two points at which the factors are. So the
properties of the transform of a product of copies of one space follow from those of one copy.

* `IntegralTransform.isMultiplicativeKernel_box`: multiplicativity of an exterior product.
* `IntegralTransform.kernelBox_unit`: triviality of an exterior product at a point.
* `IntegralTransform.PushPull.kernelBox_sections`: the pushforward of an exterior product is the
  skyscraper at the pair of points.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite

noncomputable section

namespace IntegralTransform

variable {S : Type u₁} [Category.{v₁} S] [CartesianMonoidalCategory S]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]

section Monoidal

variable {F : Sᵒᵖ ⥤ C} [F.Monoidal]

/-- The pointwise product is associative on objects. -/
theorem mulObj_assoc {Y : S} (a b c : 𝟙_ C ⟶ F.obj (op Y)) :
    mulObj (mulObj a b) c = mulObj a (mulObj b c) := by
  simp only [mulObj, Category.assoc, mulBy_mulBy]

/-- The unit is a right unit of the pointwise product. -/
theorem mulObj_unit {Y : S} (a : 𝟙_ C ⟶ F.obj (op Y)) :
    mulObj a ((point F).hom ≫ F.map (toUnit Y).op) = a := by
  rw [mulObj, mulBy_unit, Category.comp_id]

end Monoidal

variable [BraidedCategory S] [BraidedCategory C] {F : Sᵒᵖ ⥤ C} [F.Braided]

/-- The interchange law of the pointwise product. -/
theorem mulObj_mulObj_comm {Y : S} (a b c d : 𝟙_ C ⟶ F.obj (op Y)) :
    mulObj (mulObj a b) (mulObj c d) = mulObj (mulObj a c) (mulObj b d) := by
  simp only [mulObj_assoc]
  rw [← mulObj_assoc b c d, mulObj_comm b c, mulObj_assoc]

/-- An exterior product of multiplicative kernels is multiplicative along the product law. -/
theorem isMultiplicativeKernel_box {X Z X' Z' : S} {m : X ⊗ X ⟶ X} {m' : X' ⊗ X' ⟶ X'}
    {k : 𝟙_ C ⟶ F.obj (op (X ⊗ Z))} {k' : 𝟙_ C ⟶ F.obj (op (X' ⊗ Z'))}
    (hk : IsMultiplicativeKernel m k) (hk' : IsMultiplicativeKernel m' k') :
    IsMultiplicativeKernel (tensorμ X X' X X' ≫ (m ⊗ₘ m')) (kernelBox k k') := by
  let u : ((X ⊗ X') ⊗ (X ⊗ X')) ⊗ (Z ⊗ Z') ⟶ (X ⊗ X) ⊗ Z :=
    lift (fst _ _ ≫ tensorμ X X' X X' ≫ fst _ _) (snd _ _ ≫ fst Z Z')
  let u' : ((X ⊗ X') ⊗ (X ⊗ X')) ⊗ (Z ⊗ Z') ⟶ (X' ⊗ X') ⊗ Z' :=
    lift (fst _ _ ≫ tensorμ X X' X X' ≫ snd _ _) (snd _ _ ≫ snd Z Z')
  let M := tensorμ X X' X X' ≫ (m ⊗ₘ m')
  have h₁ : M ▷ (Z ⊗ Z') ≫ tensorμ X X' Z Z' ≫ fst _ _ = u ≫ m ▷ Z := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [u, M, tensorμ_fst, Category.assoc, tensorHom_fst, tensorHom_snd,
        whiskerRight_fst_assoc, whiskerRight_snd_assoc, whiskerRight_fst, whiskerRight_snd,
        lift_fst_assoc, lift_snd, tensorμ_fst_assoc]
  have h₂ : M ▷ (Z ⊗ Z') ≫ tensorμ X X' Z Z' ≫ snd _ _ = u' ≫ m' ▷ Z' := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [u', M, tensorμ_snd, Category.assoc, tensorHom_fst, tensorHom_snd,
        whiskerRight_fst_assoc, whiskerRight_snd_assoc, whiskerRight_fst, whiskerRight_snd,
        lift_fst_assoc, lift_snd, tensorμ_snd_assoc]
  rw [IsMultiplicativeKernel, kernelBox_pull (u := M ▷ (Z ⊗ Z')), h₁, h₂]
  simp only [op_comp, F.map_comp, reassoc_of% hk, reassoc_of% hk']
  simp only [← F.map_comp, ← op_comp, kernelBox_pull, Category.assoc]
  rw [mulObj_mulObj_comm]
  congr 5 <;> (apply CartesianMonoidalCategory.hom_ext <;> simp [u, u'])

/-- An exterior product of kernels trivialised at two points is trivialised at their pair. -/
theorem kernelBox_unit {X Z X' Z' : S} (e : 𝟙_ S ⟶ X) (e' : 𝟙_ S ⟶ X')
    {k : 𝟙_ C ⟶ F.obj (op (X ⊗ Z))} {k' : 𝟙_ C ⟶ F.obj (op (X' ⊗ Z'))}
    (hk : k ≫ F.map (e ▷ Z).op = (point F).hom ≫ F.map (toUnit (𝟙_ S ⊗ Z)).op)
    (hk' : k' ≫ F.map (e' ▷ Z').op = (point F).hom ≫ F.map (toUnit (𝟙_ S ⊗ Z')).op) :
    kernelBox k k' ≫ F.map (lift e e' ▷ (Z ⊗ Z')).op =
      (point F).hom ≫ F.map (toUnit (𝟙_ S ⊗ (Z ⊗ Z'))).op := by
  have h₁ : lift e e' ▷ (Z ⊗ Z') ≫ tensorμ X X' Z Z' ≫ fst _ _ =
      (𝟙_ S ◁ fst Z Z') ≫ e ▷ Z := by
    ext <;> simp [leftUnitor_hom, toUnit_unique (fst (𝟙_ S) (Z ⊗ Z')) (toUnit _)]
  have h₂ : lift e e' ▷ (Z ⊗ Z') ≫ tensorμ X X' Z Z' ≫ snd _ _ =
      (𝟙_ S ◁ snd Z Z') ≫ e' ▷ Z' := by
    ext <;> simp [leftUnitor_hom, toUnit_unique (fst (𝟙_ S) (Z ⊗ Z')) (toUnit _)]
  rw [kernelBox_pull, h₁, h₂, op_comp, op_comp, F.map_comp, F.map_comp, reassoc_of% hk,
    reassoc_of% hk', ← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, comp_toUnit, comp_toUnit,
    mulObj_unit]

/-- An exterior product of kernels pushing forward to skyscrapers pushes forward to the
skyscraper at the pair of points. -/
theorem PushPull.kernelBox_sections (P : PushPull F) {X Z X' Z' : S} (e : 𝟙_ S ⟶ X)
    (e' : 𝟙_ S ⟶ X') {k : 𝟙_ C ⟶ F.obj (op (X ⊗ Z))} {k' : 𝟙_ C ⟶ F.obj (op (X' ⊗ Z'))}
    (hk : k ≫ P.push (X ◁ toUnit Z) = (point F).hom ≫ P.push e ≫ F.map (ρ_ X).hom.op)
    (hk' : k' ≫ P.push (X' ◁ toUnit Z') = (point F).hom ≫ P.push e' ≫ F.map (ρ_ X').hom.op) :
    kernelBox k k' ≫ P.push ((X ⊗ X') ◁ toUnit (Z ⊗ Z')) =
      (point F).hom ≫ P.push (lift e e') ≫ F.map (ρ_ (X ⊗ X')).hom.op := by
  let j : (X ⊗ X') ⊗ (Z ⊗ Z') ≅ (X ⊗ Z) ⊗ (X' ⊗ Z') :=
    ⟨tensorμ X X' Z Z', tensorδ X X' Z Z', tensorμ_tensorδ X X' Z Z', tensorδ_tensorμ X X' Z Z'⟩
  have hj : j.inv ≫ (X ⊗ X') ◁ toUnit (Z ⊗ Z') =
      ((X ◁ toUnit Z ≫ (ρ_ X).hom) ⊗ₘ (X' ◁ toUnit Z' ≫ (ρ_ X').hom)) ≫ (ρ_ (X ⊗ X')).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, Iso.inv_comp_eq, rightUnitor_hom, rightUnitor_hom,
      rightUnitor_hom, whiskerLeft_fst, whiskerLeft_fst, whiskerLeft_fst]
    ext <;> simp [j]
  have h : ∀ {Y W : S} (y : 𝟙_ S ⟶ Y) {l : 𝟙_ C ⟶ F.obj (op (Y ⊗ W))},
      l ≫ P.push (Y ◁ toUnit W) = (point F).hom ≫ P.push y ≫ F.map (ρ_ Y).hom.op →
      l ≫ P.push (Y ◁ toUnit W ≫ (ρ_ Y).hom) = (point F).hom ≫ P.push y := by
    intro Y W y l hl
    rw [P.push_comp, reassoc_of% hl, P.push_iso (ρ_ Y), ← F.map_comp, ← op_comp, Iso.inv_hom_id,
      op_id, F.map_id, Category.comp_id]
  have hμ : F.map (tensorμ X X' Z Z').op = P.push j.inv := (P.push_iso j.symm).symm
  have hpt : (λ_ (𝟙_ C)).inv ≫ ((point F).hom ⊗ₘ (point F).hom) ≫ (box F _ _).hom =
      (point F).hom ≫ P.push (λ_ (𝟙_ S)).inv := by
    have hl : (point F).hom ▷ F.obj (op (𝟙_ S)) ≫ (box F (𝟙_ S) (𝟙_ S)).hom =
        (λ_ _).hom ≫ F.map (λ_ (𝟙_ S)).hom.op := by
      rw [← box_point_left (F := F) (𝟙_ S), Category.assoc, Category.assoc,
        pull_inv_hom (λ_ (𝟙_ S)), Category.comp_id]
    rw [MonoidalCategory.tensorHom_def', Category.assoc, hl, leftUnitor_naturality_assoc,
      Iso.inv_hom_id_assoc]
    exact congrArg ((point F).hom ≫ ·) (P.push_iso (λ_ (𝟙_ S)).symm).symm
  calc kernelBox k k' ≫ P.push ((X ⊗ X') ◁ toUnit (Z ⊗ Z'))
      = (λ_ (𝟙_ C)).inv ≫ ((k ≫ P.push (X ◁ toUnit Z ≫ (ρ_ X).hom)) ⊗ₘ
          (k' ≫ P.push (X' ◁ toUnit Z' ≫ (ρ_ X').hom))) ≫ (box F X X').hom ≫
            P.push (ρ_ (X ⊗ X')).inv := by
        simp only [kernelBox, Category.assoc, hμ]
        rw [← P.push_comp, hj, P.push_comp, ← reassoc_of% P.push_tensor_box,
          tensorHom_comp_tensorHom_assoc]
    _ = ((λ_ (𝟙_ C)).inv ≫ ((point F).hom ⊗ₘ (point F).hom) ≫ (box F _ _).hom) ≫
          P.push (e ⊗ₘ e') ≫ P.push (ρ_ (X ⊗ X')).inv := by
        rw [h e hk, h e' hk', ← tensorHom_comp_tensorHom]
        simp only [Category.assoc]
        rw [reassoc_of% P.push_tensor_box]
    _ = (point F).hom ≫ P.push (lift e e') ≫ F.map (ρ_ (X ⊗ X')).hom.op := by
        rw [hpt, Category.assoc, show F.map (ρ_ (X ⊗ X')).hom.op = P.push (ρ_ (X ⊗ X')).inv from
          (P.push_iso (ρ_ (X ⊗ X')).symm).symm, ← P.push_comp, ← P.push_comp, ← P.push_comp]
        congr 2
        rw [← Category.assoc]
        congr 1
        ext <;> simp

end IntegralTransform
