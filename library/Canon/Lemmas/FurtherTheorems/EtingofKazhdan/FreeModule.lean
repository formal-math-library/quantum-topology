/-
Free modules over a Hopf monoid in a symmetric monoidal category.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.ModuleCategory
import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# Free modules over a Hopf monoid

Let `B` be a Hopf monoid with invertible antipode in a symmetric monoidal category.  For every
`B`-module `M` the modules `B ⊗ M` and `M ⊗ B` with the diagonal action are free on the elements
`1 ⊗ y` and `y ⊗ 1`.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.IsFreeOn`: a module is free on a map to it.
* `FurtherTheorems.EtingofKazhdan.IsFreeOn.desc`: the linear map with given values on the generators.

## Main results

* `FurtherTheorems.EtingofKazhdan.isFreeOn_inLeft`, `FurtherTheorems.EtingofKazhdan.isFreeOn_inRight`:
  `B ⊗ M` and `M ⊗ B` are free.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace FurtherTheorems.EtingofKazhdan

attribute [local instance] monoidalCategoryStruct monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Shear

variable {B : C} [MonObj B] (D : B ⟶ B ⊗ B) (φ ψ : B ⟶ B) (Y : C) [ModObj B Y]

/-- The map `b ⊗ y ↦ b₁ ⊗ φ b₂ · y` for `D b = b₁ ⊗ b₂`. -/
def shear : B ⊗ Y ⟶ B ⊗ Y :=
  D ▷ Y ≫ (α_ B B Y).hom ≫ B ◁ (φ ▷ Y ≫ act B Y)

/-- Two consecutive actions are one along the product. -/
theorem whiskerLeft_act_whiskerRight_act : B ◁ (φ ▷ Y ≫ act B Y) ≫ ψ ▷ Y ≫ act B Y =
    (α_ B B Y).inv ≫ ((ψ ⊗ₘ φ) ≫ μ[B]) ▷ Y ≫ act B Y := by
  rw [comp_whiskerRight, Category.assoc, ModObj.mul_smul_self, MonoidalCategory.tensorHom_def,
    whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp]
  simp

/-- A shear followed by an action is the action along the convolution product. -/
@[reassoc]
theorem shear_act : shear D φ Y ≫ ψ ▷ Y ≫ act B Y = (D ≫ (ψ ⊗ₘ φ) ≫ μ[B]) ▷ Y ≫ act B Y := by
  rw [shear, Category.assoc, Category.assoc, whiskerLeft_act_whiskerRight_act,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc]

/-- Two shears compose to the shear along the convolution product. -/
theorem shear_comp (hD : D ≫ B ◁ D = D ≫ D ▷ B ≫ (α_ B B B).hom) :
    shear D φ Y ≫ shear D ψ Y = shear D (D ≫ (ψ ⊗ₘ φ) ≫ μ[B]) Y := by
  have h2 : shear D φ Y ≫ shear D ψ Y = (D ≫ D ▷ B ≫ (α_ B B B).hom) ▷ Y ≫ (α_ B (B ⊗ B) Y).hom ≫
      B ◁ ((α_ B B Y).hom ≫ B ◁ (φ ▷ Y ≫ act B Y) ≫ ψ ▷ Y ≫ act B Y) := by
    simp only [shear, Category.assoc]
    rw [whisker_exchange_assoc]
    monoidal
  rw [h2, whiskerLeft_act_whiskerRight_act, ← hD, Iso.hom_inv_id_assoc, shear]
  monoidal

/-- The shear along the unit of the convolution product is the identity. -/
theorem shear_one {e : B ⟶ 𝟙_ C} (he : D ≫ B ◁ e = (ρ_ B).inv) :
    shear D (e ≫ η[B]) Y = 𝟙 _ := by
  rw [shear, comp_whiskerRight, Category.assoc, ModObj.one_smul_self,
    MonoidalCategory.whiskerLeft_comp, ← associator_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, he]
  monoidal

end Shear

section Free

variable {B : C} [MonObj B] {U : C} {M N : Mod C B}

/-- The map `b ⊗ u ↦ b · j u` is linear for the action of `B` on itself. -/
theorem whiskerLeft_act_act (j : U ⟶ M.X) : B ◁ (B ◁ j ≫ act B M.X) ≫ act B M.X =
    (α_ B B U).inv ≫ μ[B] ▷ U ≫ B ◁ j ≫ act B M.X := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ModObj.mul_smul_self_flip,
    ← whisker_exchange_assoc]
  simp

/-- The map `b ⊗ u ↦ b · j u` sends `1 ⊗ u` to `j u`. -/
theorem one_whiskerLeft_act (j : U ⟶ M.X) :
    (λ_ U).inv ≫ η[B] ▷ U ≫ B ◁ j ≫ act B M.X = j := by
  rw [← whisker_exchange_assoc, ModObj.one_smul_self, leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The module `M` is free on `j : U ⟶ M`: the map `b ⊗ u ↦ b · j u` is invertible. -/
def IsFreeOn (j : U ⟶ M.X) : Prop :=
  IsIso (B ◁ j ≫ act B M.X)

namespace IsFreeOn

variable {j : U ⟶ M.X} (hj : IsFreeOn j)

include hj in
/-- A map out of a free module is determined by its values on the generators. -/
theorem hom_ext {f g : M ⟶ N} (h : j ≫ f.hom = j ≫ g.hom) : f = g := by
  have : IsIso (B ◁ j ≫ act B M.X) := hj
  ext
  rw [← cancel_epi (B ◁ j ≫ act B M.X), Category.assoc, Category.assoc]
  have hf : act B M.X ≫ f.hom = B ◁ f.hom ≫ act B N.X := f.isModHom.smul_hom
  have hg : act B M.X ≫ g.hom = B ◁ g.hom ≫ act B N.X := g.isModHom.smul_hom
  rw [hf, hg, ← whiskerLeft_comp_assoc, h, whiskerLeft_comp_assoc]

/-- The map out of a free module with given values on the generators. -/
noncomputable def desc (φ : U ⟶ N.X) : M ⟶ N :=
  have : IsIso (B ◁ j ≫ act B M.X) := hj
  Mod.Hom.mk' (inv (B ◁ j ≫ act B M.X) ≫ B ◁ φ ≫ act B N.X) <| by
    change act B M.X ≫ inv (B ◁ j ≫ act B M.X) ≫ B ◁ φ ≫ act B N.X =
      B ◁ (inv (B ◁ j ≫ act B M.X) ≫ B ◁ φ ≫ act B N.X) ≫ act B N.X
    rw [← cancel_epi (B ◁ (B ◁ j ≫ act B M.X)), reassoc_of% (whiskerLeft_act_act j),
      ← whiskerLeft_comp_assoc, ← Category.assoc (B ◁ j), IsIso.hom_inv_id_assoc,
      whiskerLeft_act_act]

/-- The values on the generators. -/
@[reassoc (attr := simp)]
theorem comp_desc_hom (φ : U ⟶ N.X) : j ≫ (hj.desc φ).hom = φ := by
  have : IsIso (B ◁ j ≫ act B M.X) := hj
  change j ≫ inv (B ◁ j ≫ act B M.X) ≫ B ◁ φ ≫ act B N.X = φ
  conv_lhs => enter [1]; rw [← one_whiskerLeft_act j]
  simp only [Category.assoc]
  rw [← Category.assoc (B ◁ j), IsIso.hom_inv_id_assoc, one_whiskerLeft_act]

end IsFreeOn

end Free

variable [SymmetricCategory C] {B : C} [HopfObj B] (Y : C) [ModObj B Y]

/-- The opposite comultiplication is coassociative. -/
theorem opComul_assoc : (Δ[B] ≫ (β_ B B).hom) ≫ B ◁ (Δ[B] ≫ (β_ B B).hom) =
    (Δ[B] ≫ (β_ B B).hom) ≫ (Δ[B] ≫ (β_ B B).hom) ▷ B ≫ (α_ B B B).hom := by
  have h1 : (β_ B B).hom ≫ B ◁ Δ[B] = Δ[B] ▷ B ≫ (β_ (B ⊗ B) B).hom :=
    (BraidedCategory.braiding_naturality_left Δ[B] B).symm
  have h2 : (β_ B B).hom ≫ Δ[B] ▷ B = B ◁ Δ[B] ≫ (β_ B (B ⊗ B)).hom :=
    (BraidedCategory.braiding_naturality_right B Δ[B]).symm
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    reassoc_of% h1, reassoc_of% h2]
  rw [ComonObj.comul_assoc_assoc, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc, BraidedCategory.yang_baxter]

/-- The map `b ⊗ y ↦ b₁ ⊗ b₂ · y` is invertible. -/
theorem isIso_shear : IsIso (shear Δ[B] (𝟙 B) Y) := by
  refine ⟨shear Δ[B] 𝒮[B] Y, ?_, ?_⟩
  · rw [shear_comp _ _ _ _ (ComonObj.comul_assoc B), tensorHom_id, HopfObj.antipode_left]
    exact shear_one _ _ (ComonObj.comul_counit B)
  · rw [shear_comp _ _ _ _ (ComonObj.comul_assoc B), id_tensorHom, HopfObj.antipode_right]
    exact shear_one _ _ (ComonObj.comul_counit B)

/-- The inverse of the antipode is an antipode for the opposite comultiplication. -/
theorem inv_antipode_left [IsIso 𝒮[B]] :
    (Δ[B] ≫ (β_ B B).hom) ≫ (inv 𝒮[B] ⊗ₘ 𝟙 B) ≫ μ[B] = ε[B] ≫ η[B] := by
  rw [← cancel_mono 𝒮[B]]
  simp only [Category.assoc, HopfObj.mul_antipode, HopfObj.one_antipode,
    tensorHom_comp_tensorHom_assoc, IsIso.inv_hom_id, Category.id_comp]
  simp only [← BraidedCategory.braiding_naturality_assoc, SymmetricCategory.symmetry_assoc]
  simp

/-- The inverse of the antipode is an antipode for the opposite comultiplication. -/
theorem inv_antipode_right [IsIso 𝒮[B]] :
    (Δ[B] ≫ (β_ B B).hom) ≫ (𝟙 B ⊗ₘ inv 𝒮[B]) ≫ μ[B] = ε[B] ≫ η[B] := by
  rw [← cancel_mono 𝒮[B]]
  simp only [Category.assoc, HopfObj.mul_antipode, HopfObj.one_antipode,
    tensorHom_comp_tensorHom_assoc, IsIso.inv_hom_id, Category.id_comp]
  simp only [← BraidedCategory.braiding_naturality_assoc, SymmetricCategory.symmetry_assoc]
  simp

/-- The map `b ⊗ y ↦ b₂ ⊗ b₁ · y` is invertible. -/
theorem isIso_shear_op [IsIso 𝒮[B]] : IsIso (shear (Δ[B] ≫ (β_ B B).hom) (𝟙 B) Y) := by
  have he : (Δ[B] ≫ (β_ B B).hom) ≫ B ◁ ε[B] = (ρ_ B).inv := by
    rw [Category.assoc, ← BraidedCategory.braiding_naturality_left]
    simp
  refine ⟨shear (Δ[B] ≫ (β_ B B).hom) (inv 𝒮[B]) Y, ?_, ?_⟩
  · rw [shear_comp _ _ _ _ opComul_assoc, inv_antipode_left]
    exact shear_one _ _ he
  · rw [shear_comp _ _ _ _ opComul_assoc, inv_antipode_right]
    exact shear_one _ _ he

omit [HopfObj B] [ModObj B Y] in
/-- The exchange of a unit object with one of two factors. -/
theorem tensorμ_unit_left : tensorμ B B (𝟙_ C) Y ≫ (ρ_ B).hom ▷ (B ⊗ Y) =
    (B ⊗ B) ◁ (λ_ Y).hom ≫ (α_ B B Y).hom := by
  simp only [tensorμ, braiding_tensorUnit_right]
  monoidal

omit [HopfObj B] [ModObj B Y] in
/-- The exchange of a unit object with one of two factors. -/
theorem tensorμ_unit_right : tensorμ B B Y (𝟙_ C) ≫ (B ⊗ Y) ◁ (ρ_ B).hom =
    (B ⊗ B) ◁ (ρ_ Y).hom ≫ (α_ B B Y).hom ≫ B ◁ (β_ B Y).hom ≫ (α_ B Y B).inv := by
  simp [tensorμ]

variable (M : Mod C B)

/-- The map `y ↦ 1 ⊗ y`. -/
def inLeft : M.X ⟶ (Mod.regular B ⊗ M).X :=
  (λ_ M.X).inv ≫ η[B] ▷ M.X

/-- The map `y ↦ y ⊗ 1`. -/
def inRight : M.X ⟶ (M ⊗ Mod.regular B).X :=
  (ρ_ M.X).inv ≫ M.X ◁ η[B]

/-- The map `b ⊗ y ↦ b · (1 ⊗ y)` is a shear. -/
theorem whiskerLeft_inLeft_act :
    B ◁ inLeft M ≫ act B (Mod.regular B ⊗ M).X = shear Δ[B] (𝟙 B) M.X := by
  have h : B ◁ η[B] ▷ M.X ≫ Δ[B] ▷ (B ⊗ M.X) ≫ tensorμ B B B M.X ≫ (μ[B] ⊗ₘ act B M.X) =
      Δ[B] ▷ (𝟙_ C ⊗ M.X) ≫ tensorμ B B (𝟙_ C) M.X ≫ ((ρ_ B).hom ⊗ₘ act B M.X) := by
    rw [whisker_exchange_assoc, ← tensorHom_id η[B], tensorμ_natural_right_assoc,
      tensorHom_comp_tensorHom]
    simp
  change B ◁ ((λ_ M.X).inv ≫ η[B] ▷ M.X) ≫ Δ[B] ▷ (B ⊗ M.X) ≫ tensorμ B B B M.X ≫
    (μ[B] ⊗ₘ act B M.X) = _
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h, MonoidalCategory.tensorHom_def,
    reassoc_of% tensorμ_unit_left, shear]
  simp

/-- The map `b ⊗ y ↦ b · (y ⊗ 1)` is a shear followed by the braiding. -/
theorem whiskerLeft_inRight_act :
    B ◁ inRight M ≫ act B (M ⊗ Mod.regular B).X =
      shear (Δ[B] ≫ (β_ B B).hom) (𝟙 B) M.X ≫ (β_ B M.X).hom := by
  have h : B ◁ M.X ◁ η[B] ≫ Δ[B] ▷ (M.X ⊗ B) ≫ tensorμ B B M.X B ≫ (act B M.X ⊗ₘ μ[B]) =
      Δ[B] ▷ (M.X ⊗ 𝟙_ C) ≫ tensorμ B B M.X (𝟙_ C) ≫ (act B M.X ⊗ₘ (ρ_ B).hom) := by
    rw [whisker_exchange_assoc, ← id_tensorHom M.X η[B], tensorμ_natural_right_assoc,
      tensorHom_comp_tensorHom]
    simp
  change B ◁ ((ρ_ M.X).inv ≫ M.X ◁ η[B]) ≫ Δ[B] ▷ (M.X ⊗ B) ≫ tensorμ B B M.X B ≫
    (act B M.X ⊗ₘ μ[B]) = _
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h, MonoidalCategory.tensorHom_def',
    reassoc_of% tensorμ_unit_right, shear]
  simp [← comp_whiskerRight_assoc (β_ B B).hom]


/-- The module `B ⊗ M` is free on `M`. -/
theorem isFreeOn_inLeft : IsFreeOn (inLeft M) := by
  rw [IsFreeOn, whiskerLeft_inLeft_act]
  exact isIso_shear M.X

/-- The module `M ⊗ B` is free on `M`. -/
theorem isFreeOn_inRight [IsIso 𝒮[B]] : IsFreeOn (inRight M) := by
  have := isIso_shear_op (B := B) M.X
  have : IsIso (shear (Δ[B] ≫ (β_ B B).hom) (𝟙 B) M.X ≫ (β_ B M.X).hom) := inferInstance
  rw [IsFreeOn, whiskerLeft_inRight_act]
  exact this

variable {M} in
/-- The map `y ↦ 1 ⊗ y` is natural. -/
theorem inLeft_naturality {N : Mod C B} (f : M ⟶ N) :
    f.hom ≫ inLeft N = inLeft M ≫ (Mod.regular B ◁ f).hom := by
  change f.hom ≫ (λ_ N.X).inv ≫ η[B] ▷ N.X = ((λ_ M.X).inv ≫ η[B] ▷ M.X) ≫ B ◁ f.hom
  rw [leftUnitor_inv_naturality_assoc, Category.assoc, whisker_exchange]

variable {M} in
/-- The map `y ↦ y ⊗ 1` is natural. -/
theorem inRight_naturality {N : Mod C B} (f : M ⟶ N) :
    f.hom ≫ inRight N = inRight M ≫ (f ▷ Mod.regular B).hom := by
  change f.hom ≫ (ρ_ N.X).inv ≫ N.X ◁ η[B] = ((ρ_ M.X).inv ≫ M.X ◁ η[B]) ≫ f.hom ▷ B
  rw [rightUnitor_inv_naturality_assoc, Category.assoc, whisker_exchange]

/-- The two ways to insert a unit on the left of a tensor product agree. -/
theorem inLeft_associator (N : Mod C B) :
    inLeft (M ⊗ N) ≫ (α_ (Mod.regular B).X M.X N.X).inv = inLeft M ▷ N.X := by
  change ((λ_ (M.X ⊗ N.X)).inv ≫ η[B] ▷ (M.X ⊗ N.X)) ≫ (α_ B M.X N.X).inv =
    ((λ_ M.X).inv ≫ η[B] ▷ M.X) ▷ N.X
  monoidal

/-- The two ways to insert a unit in the middle of a tensor product agree. -/
theorem inRight_associator (N : Mod C B) :
    inRight M ▷ N.X ≫ (α_ M.X (Mod.regular B).X N.X).hom = M.X ◁ inLeft N := by
  change ((ρ_ M.X).inv ≫ M.X ◁ η[B]) ▷ N.X ≫ (α_ M.X B N.X).hom =
    M.X ◁ ((λ_ N.X).inv ≫ η[B] ▷ N.X)
  monoidal

/-- The two ways to insert a unit on the right of a tensor product agree. -/
theorem whiskerLeft_inRight (N : Mod C B) :
    M.X ◁ inRight N ≫ (α_ M.X N.X (Mod.regular B).X).inv = inRight (M ⊗ N) := by
  change M.X ◁ ((ρ_ N.X).inv ≫ N.X ◁ η[B]) ≫ (α_ M.X N.X B).inv =
    (ρ_ (M.X ⊗ N.X)).inv ≫ (M.X ⊗ N.X) ◁ η[B]
  monoidal

end FurtherTheorems.EtingofKazhdan
