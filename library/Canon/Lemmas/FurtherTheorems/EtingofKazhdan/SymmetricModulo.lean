/-
The braiding of the tensor words in an almost cocommutative Hopf monoid is almost symmetric.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Coinvariants

/-!
# Braidings that are symmetric modulo an element

Let `B` be a Hopf monoid in a linear symmetric monoidal category that is cocommutative modulo `h`.
Then the braiding of the tensor words in `B` in the centre of the category of `B`-modules is a
symmetry modulo `h`.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.SymmetricModulo`: the double braiding is the identity modulo `h`.

## Main results

* `FurtherTheorems.EtingofKazhdan.CentreWord.symmetricModulo`: this holds for the tensor words in `B`.
-/

noncomputable section

universe v u w

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace FurtherTheorems.EtingofKazhdan

attribute [local instance] monoidalCategoryStruct monoidalCategory

section SymmetricModulo

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D] [Preadditive D]
  {R : Type w} [CommRing R] [Linear R D] (h : R)

/-- The double braiding of `X` and `Y` is the identity modulo `h`. -/
def SymmetricModulo (X Y : D) : Prop :=
  ∃ p : X ⊗ Y ⟶ X ⊗ Y, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ + h • p

namespace SymmetricModulo

variable {h} {X Y Z : D}

/-- The condition is symmetric. -/
theorem symm (H : SymmetricModulo h X Y) : SymmetricModulo h Y X := by
  obtain ⟨p, hp⟩ := H
  refine ⟨(β_ X Y).inv ≫ p ≫ (β_ X Y).hom, ?_⟩
  rw [← cancel_epi (β_ X Y).hom, reassoc_of% hp]
  simp

variable (h) (Y) in
/-- The unit object satisfies the condition. -/
theorem unit : SymmetricModulo h (𝟙_ D) Y :=
  ⟨0, by simp⟩

variable [MonoidalPreadditive D] [MonoidalLinear R D]

/-- The condition for a tensor product. -/
theorem tensor (HX : SymmetricModulo h X Z) (HY : SymmetricModulo h Y Z) :
    SymmetricModulo h (X ⊗ Y) Z := by
  obtain ⟨p, hp⟩ := HX
  obtain ⟨q, hq⟩ := HY
  refine ⟨(α_ X Y Z).hom ≫ (X ◁ q + X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ p ▷ Y ≫ (α_ X Z Y).hom ≫
    X ◁ (β_ Z Y).hom) ≫ (α_ X Y Z).inv, ?_⟩
  have h₁ : (β_ (X ⊗ Y) Z).hom ≫ (β_ Z (X ⊗ Y)).hom = (α_ X Y Z).hom ≫ X ◁ (β_ Y Z).hom ≫
      (α_ X Z Y).inv ≫ ((β_ X Z).hom ≫ (β_ Z X).hom) ▷ Y ≫ (α_ X Z Y).hom ≫ X ◁ (β_ Z Y).hom ≫
        (α_ X Y Z).inv := by
    simp
  have h₂ : X ◁ (β_ Y Z).hom ≫ X ◁ (β_ Z Y).hom = 𝟙 _ + h • X ◁ q := by
    rw [← MonoidalCategory.whiskerLeft_comp, hq]
    simp
  rw [h₁, hp]
  simp [Preadditive.add_comp, Preadditive.comp_add, reassoc_of% h₂, add_assoc]

end SymmetricModulo

end SymmetricModulo

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
  [MonoidalPreadditive C] {R : Type w} [CommRing R] [Linear R C] [MonoidalLinear R C] {h : R}
  {B : C} [HopfObj B]

/-- A shear is additive in the comultiplication. -/
theorem shear_add_smul (D d : B ⟶ B ⊗ B) (φ : B ⟶ B) (Y : C) [ModObj B Y] :
    shear (D + h • d) φ Y = shear D φ Y + h • shear d φ Y := by
  simp [shear, Preadditive.add_comp]

variable (B) in
/-- The map `b ↦ b₁ ⊗ S(b₂)`. -/
def comulAntipode : (Mod.regular B).X ⟶ B ⊗ (Mod.regular B).X :=
  Δ[B] ≫ B ◁ 𝒮[B]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The shear sends `b₁ ⊗ S(b₂)` to `b ⊗ 1`. -/
theorem comulAntipode_shear :
    comulAntipode B ≫ shear Δ[B] (𝟙 B) (Mod.regular B).X = inRight (Mod.regular B) := by
  change (Δ[B] ≫ B ◁ 𝒮[B]) ≫ Δ[B] ▷ B ≫ (α_ B B B).hom ≫ B ◁ (𝟙 B ▷ B ≫ μ[B]) =
    (ρ_ B).inv ≫ B ◁ η[B]
  rw [Category.assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
    ← ComonObj.comul_assoc_assoc, id_whiskerRight, Category.id_comp,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    HopfObj.antipode_right, MonoidalCategory.whiskerLeft_comp, ComonObj.comul_counit_assoc]

variable [IsIso 𝒮[B]]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The half-braiding of `B` with itself on `b ⊗ 1`. -/
theorem inRight_halfBraid : inRight (Mod.regular B) ≫ (halfBraid (Mod.regular B)).hom.hom =
    comulAntipode B ≫ shear (Δ[B] ≫ (β_ B B).hom) (𝟙 B) (Mod.regular B).X ≫
      (β_ B (Mod.regular B).X).hom := by
  have h₁ : comulAntipode B ≫ B ◁ inLeft (Mod.regular B) ≫ act B _ = inRight (Mod.regular B) := by
    rw [whiskerLeft_inLeft_act]
    exact comulAntipode_shear
  rw [← h₁, Category.assoc, Category.assoc, act_hom, ← whiskerLeft_comp_assoc, inLeft_halfBraid,
    whiskerLeft_inRight_act]
  rfl

/-- The difference between `1 ⊗ b` and the image of `b ⊗ 1` under the half-braiding of `B` with
itself, divided by `h`. -/
def braidDefect (d : B ⟶ B ⊗ B) : (Mod.regular B).X ⟶ (Mod.regular B ⊗ Mod.regular B).X :=
  comulAntipode B ≫ shear d (𝟙 B) (Mod.regular B).X ≫ (β_ B (Mod.regular B).X).hom

/-- The half-braiding of `B` with itself sends `b ⊗ 1` to `1 ⊗ b` modulo `h`. -/
theorem inRight_halfBraid_smul {d : B ⟶ B ⊗ B} (hd : h • d = Δ[B] ≫ (β_ B B).hom - Δ[B]) :
    inRight (Mod.regular B) ≫ (halfBraid (Mod.regular B)).hom.hom =
      inLeft (Mod.regular B) + h • braidDefect d := by
  have e : Δ[B] ≫ (β_ B B).hom = Δ[B] + h • d := by rw [hd]; abel
  have h₁ : inRight (Mod.regular B) ≫ (β_ B (Mod.regular B).X).hom = inLeft (Mod.regular B) := by
    change ((ρ_ B).inv ≫ B ◁ η[B]) ≫ (β_ B B).hom = (λ_ B).inv ≫ η[B] ▷ B
    simp
  rw [inRight_halfBraid, e, shear_add_smul, Preadditive.add_comp, Preadditive.comp_add,
    reassoc_of% comulAntipode_shear, Linear.smul_comp, Linear.comp_smul]
  exact congrArg (· + h • braidDefect d) h₁

/-- The linear map that sends `1 ⊗ b` to the difference of `1 ⊗ b` and its image under the double
half-braiding, divided by `h`. -/
def doubleBraidDefect (d : B ⟶ B ⊗ B) :
    Mod.regular B ⊗ Mod.regular B ⟶ Mod.regular B ⊗ Mod.regular B :=
  (isFreeOn_inLeft (Mod.regular B)).desc (braidDefect d)

/-- The double half-braiding of `B` with itself is the identity modulo `h`. -/
theorem halfBraid_halfBraid {d : B ⟶ B ⊗ B} (hd : h • d = Δ[B] ≫ (β_ B B).hom - Δ[B]) :
    (halfBraid (Mod.regular B)).hom.hom ≫ (halfBraid (Mod.regular B)).hom.hom =
      𝟙 _ + h • (doubleBraidDefect d).hom := by
  have : IsIso (B ◁ inLeft (Mod.regular B) ≫ act B _) := isFreeOn_inLeft (Mod.regular B)
  have h₁ : inLeft (Mod.regular B) ≫ (doubleBraidDefect d).hom = braidDefect d :=
    IsFreeOn.comp_desc_hom _ _
  rw [← cancel_epi (B ◁ inLeft (Mod.regular B) ≫ act B _), Category.assoc, act_hom_assoc,
    ← whiskerLeft_comp_assoc, inLeft_halfBraid, act_hom, ← whiskerLeft_comp_assoc,
    inRight_halfBraid_smul hd, Preadditive.comp_add, Category.comp_id, Linear.comp_smul,
    Category.assoc, act_hom, ← whiskerLeft_comp_assoc, h₁]
  simp

/-- A morphism of words whose underlying map is divisible by `h` is divisible by `h`. -/
theorem CentreWord.exists_smul_eq (hh : ∀ {X Y : C} {f : X ⟶ Y}, h • f = 0 → f = 0)
    {a b : CentreWord B} (f : a ⟶ b) (p : a.mod ⟶ b.mod) (hp : h • p.hom = (Hom.map f).hom) :
    ∃ q : a ⟶ b, h • q = f := by
  refine ⟨ofMap p.hom (act_hom p) fun N => sub_eq_zero.1 (hh ?_), hom_ext' hp⟩
  rw [smul_sub, ← Linear.smul_comp, ← Linear.comp_smul, ← MonoidalLinear.smul_whiskerRight,
    ← MonoidalLinear.whiskerLeft_smul, hp, map_braid, sub_self]

/-- The double braiding of `B` with itself is the identity modulo `h`. -/
theorem CentreWord.symmetricModulo_letter (hh : ∀ {X Y : C} {f : X ⟶ Y}, h • f = 0 → f = 0)
    {d : B ⟶ B ⊗ B} (hd : h • d = Δ[B] ≫ (β_ B B).hom - Δ[B]) :
    SymmetricModulo h (letter B) (letter B) := by
  have h₁ : (halfBraid (Mod.regular B)).hom.hom ≫ (halfBraid (Mod.regular B)).hom.hom - 𝟙 _ =
      h • (doubleBraidDefect d).hom := sub_eq_of_eq_add' (halfBraid_halfBraid hd)
  obtain ⟨q, hq⟩ := exists_smul_eq (a := letter B ⊗ letter B) (b := letter B ⊗ letter B) hh
    ((β_ (letter B) (letter B)).hom ≫ (β_ (letter B) (letter B)).hom + -𝟙 _)
    (doubleBraidDefect d) (h₁.symm.trans (sub_eq_add_neg _ _))
  exact ⟨q, by rw [hq]; abel⟩

/-- The double braiding of two words is the identity modulo `h`. -/
theorem CentreWord.symmetricModulo (hh : ∀ {X Y : C} {f : X ⟶ Y}, h • f = 0 → f = 0)
    {d : B ⟶ B ⊗ B} (hd : h • d = Δ[B] ≫ (β_ B B).hom - Δ[B]) (X Y : CentreWord B) :
    SymmetricModulo h X Y := by
  have h₁ (X Y : CentreWord B) (H : SymmetricModulo h (letter B) Y) :
      SymmetricModulo h X Y := by
    obtain ⟨a⟩ := X
    induction a with
    | unit => exact .unit h Y
    | letter => exact H
    | tensor a b ha hb => exact ha.tensor hb
  exact h₁ X Y (h₁ Y _ (symmetricModulo_letter hh hd)).symm

end Word

end FurtherTheorems.EtingofKazhdan
