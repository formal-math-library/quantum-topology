/-
Reduction of a linear monoidal category modulo a scalar.
-/
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Reduction of a linear monoidal category modulo a scalar

Let `h` be an element of the commutative ring `R`.  The reduction of an `R`-linear category modulo
`h` has the same objects, and its morphisms are those of the given category modulo the multiples
of `h`.  It is monoidal and braided if the given category is.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Reduction`: the reduction.
* `FurtherTheorems.EtingofKazhdan.Reduction.red`: the class of a morphism.

## Main results

* `FurtherTheorems.EtingofKazhdan.Reduction.red_eq_iff`: two morphisms have the same class if they
  differ by a multiple of `h`.
-/

noncomputable section

universe v u w

open CategoryTheory MonoidalCategory

namespace FurtherTheorems.EtingofKazhdan

/-- The objects of the reduction of a category modulo `h`. -/
@[ext]
structure Reduction {R : Type w} (h : R) (C : Type u) where
  /-- The object of the given category. -/
  of : C

namespace Reduction

variable {R : Type w} [CommRing R] (h : R) {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear R C]

/-- The morphisms that are multiples of `h`. -/
def multiples (X Y : C) : Submodule R (X ⟶ Y) :=
  LinearMap.range (h • LinearMap.id : (X ⟶ Y) →ₗ[R] (X ⟶ Y))

variable {h}

/-- A morphism is a multiple of `h` if it is `h` times a morphism. -/
theorem mem_multiples {X Y : C} {f : X ⟶ Y} : f ∈ multiples h X Y ↔ ∃ g : X ⟶ Y, f = h • g := by
  simp [multiples, eq_comm]

/-- Morphisms modulo the multiples of `h`. -/
def Hom (X Y : Reduction h C) : Type v :=
  (X.of ⟶ Y.of) ⧸ multiples h X.of Y.of

instance (X Y : Reduction h C) : AddCommGroup (Hom X Y) :=
  inferInstanceAs (AddCommGroup ((X.of ⟶ Y.of) ⧸ multiples h X.of Y.of))

instance (X Y : Reduction h C) : Module R (Hom X Y) :=
  inferInstanceAs (Module R ((X.of ⟶ Y.of) ⧸ multiples h X.of Y.of))

/-- The class of a morphism in the quotient of the space of morphisms. -/
def homMk {X Y : C} (f : X ⟶ Y) : Hom (h := h) ⟨X⟩ ⟨Y⟩ :=
  Submodule.Quotient.mk f

/-- Two morphisms have the same class if they differ by a multiple of `h`. -/
theorem homMk_eq_iff {X Y : C} {f g : X ⟶ Y} :
    homMk (h := h) f = homMk g ↔ ∃ e : X ⟶ Y, f = g + h • e := by
  refine (Submodule.Quotient.eq _).trans (mem_multiples.trans ?_)
  simp only [sub_eq_iff_eq_add']

/-- The composition of classes. -/
def comp {X Y Z : Reduction h C} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  Quotient.liftOn₂ f g (fun (f : X.of ⟶ Y.of) (g : Y.of ⟶ Z.of) => homMk (f ≫ g))
    fun f g f' g' hf hg => by
      obtain ⟨a, rfl⟩ := homMk_eq_iff.1 (Quotient.sound hf)
      obtain ⟨b, rfl⟩ := homMk_eq_iff.1 (Quotient.sound hg)
      exact homMk_eq_iff.2 ⟨f' ≫ b + a ≫ g' + h • (a ≫ b), by simp; abel⟩

instance category : Category.{v} (Reduction h C) where
  Hom X Y := Hom X Y
  id X := homMk (𝟙 X.of)
  comp f g := comp f g
  id_comp f := Quotient.inductionOn f fun f => congrArg homMk (Category.id_comp f)
  comp_id f := Quotient.inductionOn f fun f => congrArg homMk (Category.comp_id f)
  assoc f g k := Quotient.inductionOn₃ f g k fun f g k => congrArg homMk (Category.assoc f g k)

variable (h) in
/-- The class of a morphism. -/
def red {X Y : C} (f : X ⟶ Y) : (⟨X⟩ : Reduction h C) ⟶ ⟨Y⟩ :=
  homMk f

/-- Two morphisms have the same class if they differ by a multiple of `h`. -/
theorem red_eq_iff {X Y : C} {f g : X ⟶ Y} : red h f = red h g ↔ ∃ e : X ⟶ Y, f = g + h • e :=
  homMk_eq_iff

/-- A property of all classes holds for all morphisms. -/
theorem ind {X Y : Reduction h C} {P : (X ⟶ Y) → Prop} (H : ∀ f : X.of ⟶ Y.of, P (red h f))
    (f : X ⟶ Y) : P f :=
  Quotient.inductionOn f H

/-- The class of a composite. -/
theorem red_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : red h (f ≫ g) = red h f ≫ red h g :=
  rfl

variable (h C) in
/-- The functor from a category to its reduction. -/
@[simps]
def functor : C ⥤ Reduction h C where
  obj X := ⟨X⟩
  map f := red h f

instance preadditive : Preadditive (Reduction h C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Hom X Y))
  add_comp X Y Z := by
    refine ind fun f => ind fun f' => ind fun g => ?_
    exact congrArg (red h) (Preadditive.add_comp _ _ _ f f' g)
  comp_add X Y Z := by
    refine ind fun f => ind fun g => ind fun g' => ?_
    exact congrArg (red h) (Preadditive.comp_add _ _ _ f g g')

/-- The class of a sum. -/
theorem red_add {X Y : C} (f g : X ⟶ Y) : red h (f + g) = red h f + red h g :=
  rfl

/-- The class of zero. -/
@[simp]
theorem red_zero {X Y : C} : red h (0 : X ⟶ Y) = 0 :=
  rfl

section

variable {k : Type*} [CommRing k] [Algebra k R]

instance linear : Linear k (Reduction h C) where
  homModule X Y := Module.compHom (Hom X Y) (algebraMap k R)
  smul_comp X Y Z a := by
    refine ind fun f => ind fun g => ?_
    exact congrArg (red h) (Linear.smul_comp _ _ _ (algebraMap k R a) f g)
  comp_smul X Y Z := by
    refine ind fun f a => ind fun g => ?_
    exact congrArg (red h) (Linear.comp_smul _ _ _ f (algebraMap k R a) g)

end

/-- The class of a multiple of `h` is zero. -/
@[simp]
theorem red_smul_self {X Y : C} (f : X ⟶ Y) : red h (h • f) = 0 := by
  rw [← red_zero, red_eq_iff]
  exact ⟨f, by simp⟩

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]

instance monoidalCategoryStruct : MonoidalCategoryStruct (Reduction h C) where
  tensorObj X Y := ⟨X.of ⊗ Y.of⟩
  tensorUnit := ⟨𝟙_ C⟩
  whiskerLeft X Y Z f := Quotient.liftOn f (fun f : Y.of ⟶ Z.of => red h (X.of ◁ f)) <| by
    intro f g hfg
    obtain ⟨e, rfl⟩ := homMk_eq_iff.1 (Quotient.sound hfg)
    exact red_eq_iff.2 ⟨X.of ◁ e, by simp⟩
  whiskerRight {Y Z} f X := Quotient.liftOn f (fun f : Y.of ⟶ Z.of => red h (f ▷ X.of))
    fun f g hfg => by
    obtain ⟨e, rfl⟩ := homMk_eq_iff.1 (Quotient.sound hfg)
    exact red_eq_iff.2 ⟨e ▷ X.of, by simp⟩
  associator X Y Z := (functor h C).mapIso (α_ X.of Y.of Z.of)
  leftUnitor X := (functor h C).mapIso (λ_ X.of)
  rightUnitor X := (functor h C).mapIso (ρ_ X.of)

/-- The class of a tensor product. -/
theorem red_tensorHom {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    red h (f ⊗ₘ g) = red h f ⊗ₘ red h g := by
  rw [tensorHom_def]
  rfl

instance monoidalCategory : MonoidalCategory (Reduction h C) where
  tensorHom_def f g := rfl
  id_tensorHom_id X Y := by
    refine (red_tensorHom (𝟙 X.of) (𝟙 Y.of)).symm.trans ?_
    exact congrArg (red h) (MonoidalCategory.id_tensorHom_id X.of Y.of)
  tensorHom_comp_tensorHom := by
    intro X₁ Y₁ Z₁ X₂ Y₂ Z₂
    refine ind fun f₁ => ind fun f₂ => ind fun g₁ => ind fun g₂ => ?_
    simp only [← red_tensorHom, ← red_comp, MonoidalCategory.tensorHom_comp_tensorHom]
  whiskerLeft_id X Y := congrArg (red h) (MonoidalCategory.whiskerLeft_id X.of Y.of)
  id_whiskerRight X Y := congrArg (red h) (MonoidalCategory.id_whiskerRight X.of Y.of)
  associator_naturality := by
    intro X₁ X₂ X₃ Y₁ Y₂ Y₃
    refine ind fun f₁ => ind fun f₂ => ind fun f₃ => ?_
    simp only [← red_tensorHom]
    exact congrArg (red h) (MonoidalCategory.associator_naturality f₁ f₂ f₃)
  leftUnitor_naturality := ind fun f => congrArg (red h) (MonoidalCategory.leftUnitor_naturality f)
  rightUnitor_naturality :=
    ind fun f => congrArg (red h) (MonoidalCategory.rightUnitor_naturality f)
  pentagon W X Y Z := congrArg (red h) (MonoidalCategory.pentagon W.of X.of Y.of Z.of)
  triangle X Y := congrArg (red h) (MonoidalCategory.triangle X.of Y.of)

instance : MonoidalPreadditive (Reduction h C) where
  whiskerLeft_zero := congrArg (red h) MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := congrArg (red h) MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add := ind fun f => ind fun g =>
    congrArg (red h) (MonoidalPreadditive.whiskerLeft_add f g)
  add_whiskerRight := ind fun f => ind fun g =>
    congrArg (red h) (MonoidalPreadditive.add_whiskerRight f g)

instance {k : Type*} [CommRing k] [Algebra k R] : MonoidalLinear k (Reduction h C) where
  whiskerLeft_smul X _ _ a :=
    ind fun f => congrArg (red h) (MonoidalLinear.whiskerLeft_smul X.of (algebraMap k R a) f)
  smul_whiskerRight a := fun {_ _} =>
    ind fun f => fun X =>
      congrArg (red h) (MonoidalLinear.smul_whiskerRight (algebraMap k R a) f X.of)

section Braided

variable [BraidedCategory C]

instance braidedCategory : BraidedCategory (Reduction h C) where
  braiding X Y := (functor h C).mapIso (β_ X.of Y.of)
  braiding_naturality_right X _ _ :=
    ind fun f => congrArg (red h) (BraidedCategory.braiding_naturality_right X.of f)
  braiding_naturality_left := ind fun f => fun X =>
    congrArg (red h) (BraidedCategory.braiding_naturality_left f X.of)
  hexagon_forward X Y Z := congrArg (red h) (BraidedCategory.hexagon_forward X.of Y.of Z.of)
  hexagon_reverse X Y Z := congrArg (red h) (BraidedCategory.hexagon_reverse X.of Y.of Z.of)

open scoped MonObj ComonObj

section

variable (B : C)

instance [MonObj B] : MonObj (⟨B⟩ : Reduction h C) where
  one := red h η[B]
  mul := red h μ[B]
  one_mul := congrArg (red h) (MonObj.one_mul B)
  mul_one := congrArg (red h) (MonObj.mul_one B)
  mul_assoc := congrArg (red h) (MonObj.mul_assoc B)

instance [ComonObj B] : ComonObj (⟨B⟩ : Reduction h C) where
  counit := red h ε[B]
  comul := red h Δ[B]
  counit_comul := congrArg (red h) (ComonObj.counit_comul B)
  comul_counit := congrArg (red h) (ComonObj.comul_counit B)
  comul_assoc := congrArg (red h) (ComonObj.comul_assoc B)

instance [BimonObj B] : BimonObj (⟨B⟩ : Reduction h C) where
  mul_comul := by
    refine (congrArg (red h) (BimonObj.mul_comul B)).trans ?_
    rw [red_comp, red_comp, red_tensorHom, red_tensorHom]
    rfl
  one_comul := by
    refine (congrArg (red h) (BimonObj.one_comul B)).trans ?_
    rw [MonObj.tensorObj.one_def, MonObj.tensorObj.one_def, red_comp, red_tensorHom]
    rfl
  mul_counit := by
    refine (congrArg (red h) (BimonObj.mul_counit B)).trans ?_
    rw [Comon.tensorObj_counit, Comon.tensorObj_counit, red_comp, red_tensorHom]
    rfl
  one_counit := congrArg (red h) (BimonObj.one_counit B)

instance [HopfObj B] : HopfObj (⟨B⟩ : Reduction h C) where
  antipode := red h (HopfObj.antipode (X := B))
  antipode_left := congrArg (red h) (HopfObj.antipode_left B)
  antipode_right := congrArg (red h) (HopfObj.antipode_right B)

end

end Braided

instance symmetricCategory [SymmetricCategory C] : SymmetricCategory (Reduction h C) where
  symmetry X Y := congrArg (red h) (SymmetricCategory.symmetry X.of Y.of)

end Reduction

end FurtherTheorems.EtingofKazhdan
