/-
A functor from 2-handlebodies to a category with one object, by the change of genus.
-/
import Canon.CategoryTheory.Monoidal.Ribbon.LyubashenkoEnd
import Canon.Kirby.HandlebodyCategory
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# The grading of 2-handlebodies by the change of genus

`Kirby.GenusGrading.Point` has one object, with the integers, written multiplicatively, as
endomorphisms; it is a ribbon category whose end is the object with identities for all structure
morphisms.  A 2-handlebody from `g` to `h` is sent to `ofAdd (h - g)`.

* `Kirby.GenusGrading.Point`: the category.
* `Kirby.GenusGrading.theEnd`: its end.
* `Kirby.GenusGrading.functor`: the grading, a braided monoidal functor.
-/

open CategoryTheory MonoidalCategory

namespace Kirby.GenusGrading

/-- The one object. -/
structure Point : Type where

instance : Category Point where
  Hom _ _ := Multiplicative ℤ
  id _ := 1
  comp f g := f * g
  id_comp := one_mul
  comp_id := mul_one
  assoc := mul_assoc

theorem comp_eq {X Y Z : Point} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = (show Multiplicative ℤ from f) * (show Multiplicative ℤ from g) := rfl

theorem id_eq (X : Point) : (𝟙 X : X ⟶ X) = (1 : Multiplicative ℤ) := rfl

instance : MonoidalCategory Point where
  tensorObj _ _ := ⟨⟩
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom f g := (show Multiplicative ℤ from f) * (show Multiplicative ℤ from g)
  tensorUnit := ⟨⟩
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := mul_one (1 : Multiplicative ℤ)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    mul_mul_mul_comm (show Multiplicative ℤ from f₁) (show Multiplicative ℤ from f₂)
      (show Multiplicative ℤ from g₁) (show Multiplicative ℤ from g₂)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := by
    simp only [Iso.refl_hom, id_eq, comp_eq, one_mul, mul_one]
    exact mul_assoc (show Multiplicative ℤ from f₁) f₂ f₃
  leftUnitor_naturality f := by simp only [Iso.refl_hom, id_eq, comp_eq, one_mul, mul_one]
  rightUnitor_naturality f := by simp only [Iso.refl_hom, id_eq, comp_eq, one_mul, mul_one]
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance : BraidedCategory Point where
  braiding _ _ := Iso.refl _
  braiding_naturality_right _ _ _ f := mul_comm (show Multiplicative ℤ from f) 1
  braiding_naturality_left f _ := mul_comm (show Multiplicative ℤ from f) 1
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl

instance exactPairing (X : Point) : ExactPairing X X where
  coevaluation' := (1 : Multiplicative ℤ)
  evaluation' := (1 : Multiplicative ℤ)
  coevaluation_evaluation' := rfl
  evaluation_coevaluation' := rfl

instance : RightRigidCategory Point where
  rightDual X := ⟨X⟩

instance : RibbonCategory Point where
  twist _ := Iso.refl _
  twist_naturality f := mul_comm (show Multiplicative ℤ from f) 1
  twist_tensor _ _ := rfl
  twist_rightDual _ := rfl

/-- The end: the object, with identities for all structure morphisms. -/
def theEnd : RibbonCategory.LyubashenkoEnd Point where
  obj := ⟨⟩
  π _ := (1 : Multiplicative ℤ)
  dinatural f := by
    change (1 : Multiplicative ℤ) * f = 1 * rightAdjointMate f
    refine congrArg _ ?_
    change (show Multiplicative ℤ from f) = 1 * (1 * ((show Multiplicative ℤ from f) * (1 * (1 * 1))))
    simp only [one_mul, mul_one]
  universal M g hg := ⟨g ⟨⟩, fun X => (mul_one (show Multiplicative ℤ from g ⟨⟩)), fun h hh =>
    (mul_one (show Multiplicative ℤ from h)).symm.trans (hh ⟨⟩)⟩
  mul := (1 : Multiplicative ℤ)
  mul_π _ := rfl
  one := (1 : Multiplicative ℤ)
  one_π _ := rfl
  counit := (1 : Multiplicative ℤ)
  counit_π := rfl
  comul := (1 : Multiplicative ℤ)
  comul_π _ _ := rfl
  antipode := (1 : Multiplicative ℤ)
  antipode_π _ := rfl
  ribbon := Iso.refl _
  ribbon_π _ := rfl

/-- The grading of a 2-handlebody from `g` to `h`. -/
def degree (X Y : HandlebodyCat) : Multiplicative ℤ :=
  Multiplicative.ofAdd ((Y.genus : ℤ) - X.genus)

/-- The grading as a functor. -/
def functor : HandlebodyCat ⥤ Point where
  obj _ := ⟨⟩
  map {X Y} _ := degree X Y
  map_id X := by simp [degree, id_eq]
  map_comp {X Y Z} _ _ := by
    rw [comp_eq]
    simp [degree]

theorem functor_map {X Y : HandlebodyCat} (f : X ⟶ Y) : functor.map f = degree X Y := rfl

theorem degree_tensor (X Y X' Y' : HandlebodyCat) :
    degree (X ⊗ Y) (X' ⊗ Y') = degree X X' * degree Y Y' := by
  simp only [degree, ← ofAdd_add]
  refine congrArg Multiplicative.ofAdd ?_
  change ((X'.genus + Y'.genus : ℕ) : ℤ) - (X.genus + Y.genus : ℕ) = _
  push_cast
  ring

theorem degree_self (X : HandlebodyCat) : degree X X = 1 := by simp [degree]

theorem degree_eq {X Y : HandlebodyCat} (h : X.genus = Y.genus) : degree X Y = 1 := by
  simp [degree, h]

instance : functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {X Y} f X' => by
        change degree X Y * 1 = 1 * degree (X ⊗ X') (Y ⊗ X')
        rw [degree_tensor, degree_self, one_mul, mul_one]
      μIso_hom_natural_right := fun {X Y} X' f => by
        change degree X Y * 1 = 1 * degree (X' ⊗ X) (X' ⊗ Y)
        rw [degree_tensor, degree_self, one_mul, mul_one, one_mul]
      associativity := fun X Y Z => by
        have h : functor.map (α_ X Y Z).hom = (1 : Multiplicative ℤ) :=
          degree_eq (Nat.add_assoc _ _ _)
        simp only [h]
        rfl
      left_unitality := fun X => by
        have h : functor.map (λ_ X).hom = (1 : Multiplicative ℤ) := degree_eq (Nat.zero_add _)
        simp only [h]
        rfl
      right_unitality := fun X => by
        have h : functor.map (ρ_ X).hom = (1 : Multiplicative ℤ) := degree_eq (Nat.add_zero _)
        simp only [h]
        rfl }

instance : functor.Braided where
  braided X Y := by
    change (1 : Multiplicative ℤ) * degree (X ⊗ Y) (Y ⊗ X) = 1 * 1
    rw [degree_eq (X := X ⊗ Y) (Y := Y ⊗ X) (Nat.add_comm X.genus Y.genus)]

end Kirby.GenusGrading
