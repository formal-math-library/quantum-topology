/-
Objects with a trivialisation, and 2-morphisms measured by a scalar.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Trivialised objects over a fixed object

Fix an object `Z` of a linear bicategory. A trivialised object over `Z` is an object with a
1-morphism to `Z`; a 1-morphism of trivialised objects is one that commutes with these up to a
chosen invertible 2-morphism. A 2-morphism between such 1-morphisms *has value* `c` when it
carries one chosen 2-morphism to `c` times the other. These form a bicategory, in which a
composite of 2-morphisms has the product of the values as its value.

## Main definitions

* `HigherFusion.Trivialised`: the bicategory of trivialised objects over `Z`.
* `HigherFusion.Trivialised.eq_value`: the value of a 2-morphism is unique.
* `HigherFusion.Trivialised.cell₂OfWhiskerRight`: the value is detected after composing with a
  further 1-morphism.
-/

universe w w' v u

open CategoryTheory Bicategory

namespace HigherFusion

/-- An object with a 1-morphism to `Z`. -/
structure Trivialised {B : Type u} [Bicategory.{w', v} B] (k : Type w) (Z : B) where
  /-- The object. -/
  obj : B
  /-- Its trivialisation. -/
  triv : obj ⟶ Z

namespace Trivialised

variable {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  {k : Type w} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] {Z : B}

/-- A 1-morphism commuting with the trivialisations up to a chosen 2-isomorphism. -/
structure Hom₁ (P Q : Trivialised k Z) where
  /-- The 1-morphism. -/
  hom : P.obj ⟶ Q.obj
  /-- Its compatibility with the trivialisations. -/
  cmp : hom ≫ Q.triv ≅ P.triv

/-- A 2-morphism together with its value. -/
@[ext]
structure Hom₂ {P Q : Trivialised k Z} (e f : Hom₁ P Q) where
  /-- The 2-morphism. -/
  cell : e.hom ⟶ f.hom
  /-- The value. -/
  value : k
  /-- The defining equation of the value. -/
  law : cell ▷ Q.triv ≫ f.cmp.hom = value • e.cmp.hom

instance (P Q : Trivialised k Z) : Category (Hom₁ P Q) where
  Hom e f := Hom₂ e f
  id e := ⟨𝟙 e.hom, 1, by simp⟩
  comp {e f g} η θ := ⟨η.cell ≫ θ.cell, η.value * θ.value, by
    rw [comp_whiskerRight, Category.assoc, θ.law, Linear.comp_smul, η.law, smul_smul,
      mul_comm θ.value]⟩
  id_comp η := Hom₂.ext (Category.id_comp _) (one_mul _)
  comp_id η := Hom₂.ext (Category.comp_id _) (mul_one _)
  assoc η θ ζ := Hom₂.ext (Category.assoc _ _ _) (mul_assoc _ _ _)

/-- An invertible 2-morphism with value one. -/
@[simps]
def isoOfEq {P Q : Trivialised k Z} {e f : Hom₁ P Q} (η : e.hom ≅ f.hom)
    (h : η.hom ▷ Q.triv ≫ f.cmp.hom = e.cmp.hom) : e ≅ f where
  hom := ⟨η.hom, 1, by rw [h, one_smul]⟩
  inv := ⟨η.inv, 1, by
    rw [one_smul, ← h, ← Category.assoc, ← comp_whiskerRight, η.inv_hom_id, id_whiskerRight,
      Category.id_comp]⟩
  hom_inv_id := Hom₂.ext η.hom_inv_id (one_mul _)
  inv_hom_id := Hom₂.ext η.inv_hom_id (one_mul _)

/-- The composite of two compatible 1-morphisms. -/
@[simps]
def comp₁ {P Q R : Trivialised k Z} (e : Hom₁ P Q) (f : Hom₁ Q R) : Hom₁ P R :=
  ⟨e.hom ≫ f.hom, α_ e.hom f.hom R.triv ≪≫ whiskerLeftIso e.hom f.cmp ≪≫ e.cmp⟩

/-- Whiskering on the left keeps the value. -/
def whiskerLeft₂ {P Q R : Trivialised k Z} (e : Hom₁ P Q) {f g : Hom₁ Q R} (η : Hom₂ f g) :
    Hom₂ (comp₁ e f) (comp₁ e g) :=
  ⟨e.hom ◁ η.cell, η.value, by
    simp only [comp₁, Iso.trans_hom, whiskerLeftIso_hom]
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, η.law,
      LocallyLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
    rfl⟩

/-- Whiskering on the right keeps the value. -/
def whiskerRight₂ {P Q R : Trivialised k Z} {e f : Hom₁ P Q} (η : Hom₂ e f) (g : Hom₁ Q R) :
    Hom₂ (comp₁ e g) (comp₁ f g) :=
  ⟨η.cell ▷ g.hom, η.value, by
    simp only [comp₁, Iso.trans_hom, whiskerLeftIso_hom]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, η.law, Linear.comp_smul,
      Linear.comp_smul]
    rfl⟩

instance : CategoryStruct (Trivialised k Z) where
  Hom P Q := Hom₁ P Q
  id P := ⟨𝟙 P.obj, λ_ P.triv⟩
  comp e f := comp₁ e f

omit [∀ a b : B, Preadditive (a ⟶ b)] [Field k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] in
@[simp]
theorem id_cmp (P : Trivialised k Z) : (𝟙 P : P ⟶ P).cmp = λ_ P.triv :=
  rfl

omit [∀ a b : B, Preadditive (a ⟶ b)] [Field k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] in
@[simp]
theorem comp_cmp {P Q R : Trivialised k Z} (e : P ⟶ Q) (f : Q ⟶ R) :
    (e ≫ f).cmp = α_ e.hom f.hom R.triv ≪≫ whiskerLeftIso e.hom f.cmp ≪≫ e.cmp :=
  rfl

omit [∀ a b : B, Preadditive (a ⟶ b)] [Field k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] in
@[simp]
theorem comp_hom {P Q R : Trivialised k Z} (e : P ⟶ Q) (f : Q ⟶ R) :
    (e ≫ f).hom = e.hom ≫ f.hom :=
  rfl

omit [∀ a b : B, Preadditive (a ⟶ b)] [Field k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] in
@[simp]
theorem id_hom (P : Trivialised k Z) : (𝟙 P : P ⟶ P).hom = 𝟙 P.obj :=
  rfl

instance (P Q : Trivialised k Z) : Category (P ⟶ Q) :=
  inferInstanceAs (Category (Hom₁ P Q))

/-- The associator of compatible 1-morphisms. -/
def assoc₁ {P Q R S : Trivialised k Z} (e : P ⟶ Q) (f : Q ⟶ R) (g : R ⟶ S) :
    (e ≫ f) ≫ g ≅ e ≫ f ≫ g :=
  isoOfEq (α_ e.hom f.hom g.hom) (by
    simp only [comp_cmp, comp_hom, Iso.trans_hom, whiskerLeftIso_hom]
    bicategory)

/-- The left unitor of compatible 1-morphisms. -/
def leftUnit₁ {P Q : Trivialised k Z} (e : P ⟶ Q) : 𝟙 P ≫ e ≅ e :=
  isoOfEq (λ_ e.hom) (by
    simp only [comp_cmp, id_cmp, id_hom, Iso.trans_hom, whiskerLeftIso_hom]
    rw [Bicategory.id_whiskerLeft]
    bicategory)

/-- The right unitor of compatible 1-morphisms. -/
def rightUnit₁ {P Q : Trivialised k Z} (e : P ⟶ Q) : e ≫ 𝟙 Q ≅ e :=
  isoOfEq (ρ_ e.hom) (by
    simp only [comp_cmp, id_cmp, id_hom, Iso.trans_hom, whiskerLeftIso_hom]
    bicategory)

instance : Bicategory (Trivialised k Z) where
  whiskerLeft e _ _ η := whiskerLeft₂ e η
  whiskerRight η g := whiskerRight₂ η g
  associator e f g := assoc₁ e f g
  leftUnitor e := leftUnit₁ e
  rightUnitor e := rightUnit₁ e
  whiskerLeft_id := by intros; exact Hom₂.ext (Bicategory.whiskerLeft_id _ _) rfl
  whiskerLeft_comp := by intros; exact Hom₂.ext (Bicategory.whiskerLeft_comp _ _ _) rfl
  id_whiskerLeft := by
    intros
    exact Hom₂.ext (Bicategory.id_whiskerLeft _) (by
      change _ = 1 * (_ * 1)
      simp; rfl)
  comp_whiskerLeft := by
    intros
    exact Hom₂.ext (Bicategory.comp_whiskerLeft _ _ _) (by
      change _ = 1 * (_ * 1)
      simp; rfl)
  id_whiskerRight := by intros; exact Hom₂.ext (Bicategory.id_whiskerRight _ _) rfl
  comp_whiskerRight := by intros; exact Hom₂.ext (Bicategory.comp_whiskerRight _ _ _) rfl
  whiskerRight_id := by
    intros
    exact Hom₂.ext (Bicategory.whiskerRight_id _) (by
      change _ = 1 * (_ * 1)
      simp; rfl)
  whiskerRight_comp := by
    intros
    exact Hom₂.ext (Bicategory.whiskerRight_comp _ _ _) (by
      change _ = 1 * (_ * 1)
      simp; rfl)
  whisker_assoc := by
    intros
    exact Hom₂.ext (Bicategory.whisker_assoc _ _ _) (by
      change _ = 1 * (_ * 1)
      simp; rfl)
  whisker_exchange η θ := Hom₂.ext (Bicategory.whisker_exchange _ _) (mul_comm _ _)
  pentagon := by
    intros
    exact Hom₂.ext (Bicategory.pentagon _ _ _ _) (by
    change (1 : k) * (1 * 1) = 1 * 1
    simp)
  triangle := by
    intros
    exact Hom₂.ext (Bicategory.triangle _ _) (by
    change (1 : k) * 1 = 1
    simp)

omit [LocallyLinear k B] in
/-- The value of a 2-morphism is determined by the 2-morphism, as soon as the comparison of its
source is not zero. -/
theorem eq_value {P Q : Trivialised k Z} {e f : P ⟶ Q} (η θ : e ⟶ f) (hcell : η.cell = θ.cell)
    (hP : e.cmp.hom ≠ 0) : η.value = θ.value := by
  by_contra h
  refine hP ((smul_eq_zero.1 (?_ : (η.value - θ.value) • e.cmp.hom = 0)).resolve_left
    (sub_ne_zero.2 h))
  rw [sub_smul, ← η.law, ← θ.law, hcell, sub_self]

/-- A 2-morphism whose whiskering with a 1-morphism has a value has that value. -/
def cell₂OfWhiskerRight {P Q R : Trivialised k Z} {e f : P ⟶ Q} (g : Q ⟶ R)
    (η : e.hom ⟶ f.hom) (c : k) (h : (η ▷ g.hom) ▷ R.triv ≫ (f ≫ g).cmp.hom = c • (e ≫ g).cmp.hom) :
    e ⟶ f :=
  ⟨η, c, by
    simp only [comp_cmp, Iso.trans_hom, whiskerLeftIso_hom] at h
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc] at h
    rw [← cancel_epi (e.hom ◁ g.cmp.hom), ← cancel_epi ((α_ e.hom g.hom R.triv).hom), h,
      Linear.comp_smul, Linear.comp_smul]
    rfl⟩

end Trivialised

end HigherFusion
