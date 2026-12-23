/-
A Hopf monoid as a cocommutative comonoid in the centre of the category of its modules.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.FreeModule
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.CommComon_

/-!
# A Hopf monoid in the centre of the category of its modules

Let `B` be a Hopf monoid with invertible antipode in a symmetric monoidal category.  There is
exactly one linear map `B ⊗ M ⟶ M ⊗ B` that sends `1 ⊗ y` to `y ⊗ 1`, for every `B`-module `M`.
These maps make `B`, with its left multiplication, an object of the Drinfeld centre of the category
of `B`-modules, and a cocommutative comonoid there.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.halfBraid`: the isomorphism `B ⊗ M ≅ M ⊗ B`.
* `FurtherTheorems.EtingofKazhdan.centreObj`: the object of the centre.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace FurtherTheorems.EtingofKazhdan

attribute [local instance] monoidalCategoryStruct monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {B : C}
  [HopfObj B] (M : Mod C B)

variable [IsIso 𝒮[B]]

/-- The isomorphism `B ⊗ M ≅ M ⊗ B` with `1 ⊗ y ↦ y ⊗ 1`. -/
noncomputable def halfBraid : Mod.regular B ⊗ M ≅ M ⊗ Mod.regular B where
  hom := (isFreeOn_inLeft M).desc (inRight M)
  inv := (isFreeOn_inRight M).desc (inLeft M)
  hom_inv_id := (isFreeOn_inLeft M).hom_ext (by simp)
  inv_hom_id := (isFreeOn_inRight M).hom_ext (by simp)

/-- The isomorphism `B ⊗ M ≅ M ⊗ B` sends `1 ⊗ y` to `y ⊗ 1`. -/
@[reassoc (attr := simp)]
theorem inLeft_halfBraid : inLeft M ≫ (halfBraid M).hom.hom = inRight M :=
  IsFreeOn.comp_desc_hom _ _

variable (B) in
/-- The bimonoid `B` with its left multiplication, as an object of the centre of the category of its
modules. -/
noncomputable def centreObj : Center (Mod C B) where
  fst := Mod.regular B
  snd :=
    { β := fun M => halfBraid M
      monoidal := fun M N => (isFreeOn_inLeft _).hom_ext <| by
        simp only [Mod.comp_hom', associator_inv_hom, associator_hom_hom, whiskerLeft_hom,
          whiskerRight_hom, inLeft_halfBraid]
        rw [reassoc_of% inLeft_associator M N, ← comp_whiskerRight_assoc, inLeft_halfBraid,
          reassoc_of% inRight_associator M N, ← whiskerLeft_comp_assoc, inLeft_halfBraid,
          whiskerLeft_inRight]
      naturality := fun {M N} f => (isFreeOn_inLeft _).hom_ext <| by
        rw [Mod.comp_hom', Mod.comp_hom', ← reassoc_of% (inLeft_naturality f), inLeft_halfBraid,
          inLeft_halfBraid_assoc, inRight_naturality] }

omit [IsIso 𝒮[B]] in
variable (B) in
/-- The comultiplication is linear. -/
def comulHom : Mod.regular B ⟶ Mod.regular B ⊗ Mod.regular B :=
  Mod.Hom.mk' Δ[B] <| by
    change μ[B] ≫ Δ[B] = B ◁ Δ[B] ≫ Δ[B] ▷ (B ⊗ B) ≫ tensorμ B B B B ≫ (μ[B] ⊗ₘ μ[B])
    rw [← MonoidalCategory.tensorHom_def'_assoc]
    exact BimonObj.mul_comul B

variable (B) in
/-- The counit is linear. -/
def counitHom : Mod.regular B ⟶ 𝟙_ (Mod C B) :=
  Mod.Hom.mk' ε[B] <| by
    change μ[B] ≫ ε[B] = B ◁ ε[B] ≫ ε[B] ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom
    rw [← MonoidalCategory.tensorHom_def'_assoc]
    exact BimonObj.mul_counit B

omit [IsIso 𝒮[B]] in
/-- The counit sends `1 ⊗ y` to `y`. -/
theorem inLeft_counit : inLeft M ≫ (counitHom B ▷ M).hom = (λ_ M.X).inv := by
  change ((λ_ M.X).inv ≫ η[B] ▷ M.X) ≫ ε[B] ▷ M.X = _
  rw [Category.assoc, ← comp_whiskerRight, BimonObj.one_counit, id_whiskerRight, Category.comp_id]

omit [IsIso 𝒮[B]] in
/-- The counit sends `y ⊗ 1` to `y`. -/
theorem inRight_counit : inRight M ≫ (M ◁ counitHom B).hom = (ρ_ M.X).inv := by
  change ((ρ_ M.X).inv ≫ M.X ◁ η[B]) ≫ M.X ◁ ε[B] = _
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, BimonObj.one_counit,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

omit [IsIso 𝒮[B]] in
/-- The comultiplication sends `1` to `1 ⊗ 1`. -/
theorem one_comul' : η[B] ≫ Δ[B] = η[B] ≫ (ρ_ B).inv ≫ B ◁ η[B] := by
  have h : η[B] ≫ Δ[B] = (λ_ (𝟙_ C)).inv ≫ (η[B] ⊗ₘ η[B]) := by
    rw [BimonObj.one_comul]; rfl
  rw [h, MonoidalCategory.tensorHom_def, rightUnitor_inv_naturality_assoc, unitors_inv_equal]

omit [IsIso 𝒮[B]] in
/-- The comultiplication sends `1 ⊗ y` to `1 ⊗ (1 ⊗ y)`. -/
theorem inLeft_comul : inLeft M ≫ (comulHom B ▷ M).hom ≫ (α_ _ _ _).hom =
    inLeft M ≫ (Mod.regular B).X ◁ inLeft M := by
  change ((λ_ M.X).inv ≫ η[B] ▷ M.X) ≫ Δ[B] ▷ M.X ≫ (α_ B B M.X).hom =
    ((λ_ M.X).inv ≫ η[B] ▷ M.X) ≫ B ◁ ((λ_ M.X).inv ≫ η[B] ▷ M.X)
  rw [Category.assoc, ← comp_whiskerRight_assoc, one_comul']
  monoidal

omit [IsIso 𝒮[B]] in
/-- The comultiplication sends `y ⊗ 1` to `y ⊗ (1 ⊗ 1)`. -/
theorem inRight_comul : inRight M ≫ (M ◁ comulHom B).hom =
    inRight M ≫ inRight M ▷ (Mod.regular B).X ≫ (α_ _ _ _).hom := by
  change ((ρ_ M.X).inv ≫ M.X ◁ η[B]) ≫ M.X ◁ Δ[B] =
    ((ρ_ M.X).inv ≫ M.X ◁ η[B]) ≫ ((ρ_ M.X).inv ≫ M.X ◁ η[B]) ▷ B ≫ (α_ M.X B B).hom
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, one_comul', Category.assoc,
    whisker_exchange_assoc]
  monoidal

omit [IsIso 𝒮[B]] in
/-- Inserting a unit on the left commutes with inserting one on the right. -/
theorem inLeft_inRight : inLeft M ≫ (Mod.regular B).X ◁ inRight M ≫ (α_ _ _ _).inv =
    inRight M ≫ inLeft M ▷ (Mod.regular B).X := by
  change ((λ_ M.X).inv ≫ η[B] ▷ M.X) ≫ B ◁ ((ρ_ M.X).inv ≫ M.X ◁ η[B]) ≫ (α_ B M.X B).inv =
    ((ρ_ M.X).inv ≫ M.X ◁ η[B]) ≫ ((λ_ M.X).inv ≫ η[B] ▷ M.X) ▷ B
  rw [Category.assoc, ← whisker_exchange_assoc]
  monoidal

/-- The comultiplication of `B` makes it a comonoid in the centre. -/
noncomputable instance : ComonObj (centreObj B) where
  counit := ⟨counitHom B, fun M => (isFreeOn_inLeft _).hom_ext <| by
    change inLeft M ≫ (counitHom B ▷ M).hom ≫ (λ_ M.X).hom ≫ (ρ_ M.X).inv =
      inLeft M ≫ (halfBraid M).hom.hom ≫ (M ◁ counitHom B).hom
    rw [reassoc_of% inLeft_counit, inLeft_halfBraid_assoc, inRight_counit]
    exact Iso.inv_hom_id_assoc (λ_ M.X) _⟩
  comul := ⟨comulHom B, fun M => (isFreeOn_inLeft _).hom_ext <| by
    change inLeft M ≫ (comulHom B ▷ M).hom ≫ (α_ _ _ _).hom ≫
      (Mod.regular B).X ◁ (halfBraid M).hom.hom ≫ (α_ _ _ _).inv ≫
        (halfBraid M).hom.hom ▷ (Mod.regular B).X ≫ (α_ _ _ _).hom =
      inLeft M ≫ (halfBraid M).hom.hom ≫ (M ◁ comulHom B).hom
    rw [reassoc_of% inLeft_comul, ← whiskerLeft_comp_assoc, inLeft_halfBraid,
      reassoc_of% inLeft_inRight, ← comp_whiskerRight_assoc, inLeft_halfBraid,
      inLeft_halfBraid_assoc, inRight_comul]⟩
  counit_comul := Center.ext _ _ <| by
    rw [Center.leftUnitor_inv_f]
    exact Mod.hom_ext _ _ (ComonObj.counit_comul B)
  comul_counit := Center.ext _ _ <| by
    rw [Center.rightUnitor_inv_f]
    exact Mod.hom_ext _ _ (ComonObj.comul_counit B)
  comul_assoc := Center.ext _ _ (Mod.hom_ext _ _ (ComonObj.comul_assoc B))

variable (B) in
/-- The unit of `B`. -/
def inOne : 𝟙_ C ⟶ (Mod.regular B).X :=
  η[B]

omit [IsIso 𝒮[B]] in
variable (B) in
/-- The bimonoid is free on its unit. -/
theorem isFreeOn_one : IsFreeOn (inOne B) := by
  have : IsIso (B ◁ η[B] ≫ μ[B]) := by
    rw [MonObj.mul_one]
    infer_instance
  exact this

omit [IsIso 𝒮[B]] in
/-- The comultiplication sends `1` to `1 ⊗ 1`. -/
theorem inOne_comul : inOne B ≫ (comulHom B).hom = inOne B ≫ inLeft (Mod.regular B) := by
  change η[B] ≫ Δ[B] = η[B] ≫ (λ_ B).inv ≫ η[B] ▷ B
  rw [one_comul', rightUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc,
    whisker_exchange, unitors_inv_equal]

/-- The comonoid `B` in the centre is cocommutative. -/
instance : IsCommComonObj (centreObj B) where
  comul_comm := Center.ext _ _ <| (isFreeOn_one B).hom_ext <| by
    change inOne B ≫ (comulHom B).hom ≫ (halfBraid (Mod.regular B)).hom.hom =
      inOne B ≫ (comulHom B).hom
    rw [reassoc_of% inOne_comul, inLeft_halfBraid]
    exact (one_comul' (B := B)).symm

end FurtherTheorems.EtingofKazhdan
