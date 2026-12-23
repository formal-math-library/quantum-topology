/-
Formal series of morphisms of a linear symmetric monoidal category.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.PolynomialLinear
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The category of formal series of morphisms

For a preadditive category `C` the category `Series C` has the objects of `C` and, as morphisms,
the formal series `∑ fₙ ħⁿ` of morphisms of `C`.  A symmetric monoidal structure of `C` that is
additive in both factors extends to `Series C`, with constraints that are constant in `ħ`.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Series C`: the category.
* `FurtherTheorems.EtingofKazhdan.Series.const`: the constant series of a morphism.
* `FurtherTheorems.EtingofKazhdan.Series.shift`: multiplication by `ħ`.
* `FurtherTheorems.EtingofKazhdan.Series.constantTerm`: the functor of constant terms.

## Main results

* `FurtherTheorems.EtingofKazhdan.Series.isIso_of_coeff_zero`: a series whose constant term is an
  isomorphism is one.
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory Finset
open scoped Polynomial

namespace FurtherTheorems.EtingofKazhdan

/-- An object of `C`, as an object of the category whose morphisms are formal series. -/
@[ext]
structure Series (C : Type u) where
  /-- The underlying object. -/
  obj : C

namespace Series

section Category

variable {C : Type u} [Category.{v} C]

/-- A formal series of morphisms. -/
@[ext]
structure Hom (X Y : Series C) : Type v where
  /-- The coefficients. -/
  coeff : ℕ → (X.obj ⟶ Y.obj)

variable [Preadditive C]

/-- The Cauchy product with a series that has only a constant term. -/
theorem sum_single_comp {X Y Z : C} (f : X ⟶ Y) (g : ℕ → (Y ⟶ Z)) (n : ℕ) :
    ∑ p ∈ antidiagonal n, (Pi.single 0 f : ℕ → (X ⟶ Y)) p.1 ≫ g p.2 = f ≫ g n := by
  rw [sum_eq_single (0, n)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    have ha : a ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hab)
    simp [ha]
  · simp

/-- The Cauchy product with a series that has only a constant term, on the right. -/
theorem sum_comp_single {X Y Z : C} (f : ℕ → (X ⟶ Y)) (g : Y ⟶ Z) (n : ℕ) :
    ∑ p ∈ antidiagonal n, f p.1 ≫ (Pi.single 0 g : ℕ → (Y ⟶ Z)) p.2 = f n ≫ g := by
  rw [sum_eq_single (n, 0)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    have hb : b ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hab)
    simp [hb]
  · simp

instance category : Category (Series C) where
  Hom := Hom
  id X := ⟨Pi.single 0 (𝟙 X.obj)⟩
  comp f g := ⟨fun n => ∑ p ∈ antidiagonal n, f.coeff p.1 ≫ g.coeff p.2⟩
  id_comp f := Hom.ext (funext fun n => (sum_single_comp _ f.coeff n).trans (Category.id_comp _))
  comp_id f := Hom.ext (funext fun n => (sum_comp_single f.coeff _ n).trans (Category.comp_id _))
  assoc f g h := Hom.ext <| funext fun n => by
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    rw [sum_sigma', sum_sigma']
    refine sum_nbij' (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
      (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩) ?_ ?_ ?_ ?_ ?_ <;>
    rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩ hx <;>
    simp only [mem_sigma, mem_antidiagonal] at hx ⊢ <;>
    obtain ⟨rfl, rfl⟩ := hx
    · exact ⟨by omega, trivial⟩
    · exact ⟨by omega, trivial⟩
    · rfl
    · rfl

/-- The constant series of a morphism. -/
def const {X Y : Series C} (f : X.obj ⟶ Y.obj) : X ⟶ Y :=
  ⟨Pi.single 0 f⟩

variable {X Y Z : Series C}

/-- Series with the same coefficients are equal. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : ∀ n, f.coeff n = g.coeff n) : f = g :=
  Hom.ext (funext h)

/-- The coefficients of a composite. -/
theorem coeff_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    (f ≫ g).coeff n = ∑ p ∈ antidiagonal n, f.coeff p.1 ≫ g.coeff p.2 :=
  rfl

/-- The constant term of a composite. -/
@[simp]
theorem coeff_comp_zero (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).coeff 0 = f.coeff 0 ≫ g.coeff 0 := by
  simp [coeff_comp]

/-- The constant term of an identity. -/
@[simp]
theorem coeff_id_zero (X : Series C) : Hom.coeff (𝟙 X) 0 = 𝟙 X.obj :=
  Pi.single_eq_same (M := fun _ => X.obj ⟶ X.obj) 0 _

/-- The constant term of a constant series. -/
@[simp]
theorem coeff_const_zero (f : X.obj ⟶ Y.obj) : (const f : X ⟶ Y).coeff 0 = f := by
  simp [const]

/-- The other terms of a constant series vanish. -/
@[simp]
theorem coeff_const_succ (f : X.obj ⟶ Y.obj) (n : ℕ) : (const f : X ⟶ Y).coeff (n + 1) = 0 := by
  simp [const]

/-- Composition with a constant series on the left acts on the coefficients. -/
@[simp]
theorem coeff_const_comp (f : X.obj ⟶ Y.obj) (g : Y ⟶ Z) (n : ℕ) :
    (const f ≫ g).coeff n = f ≫ g.coeff n :=
  sum_single_comp f g.coeff n

/-- Composition with a constant series on the right acts on the coefficients. -/
@[simp]
theorem coeff_comp_const (f : X ⟶ Y) (g : Y.obj ⟶ Z.obj) (n : ℕ) :
    (f ≫ const g).coeff n = f.coeff n ≫ g :=
  sum_comp_single f.coeff g n

/-- The constant series of an identity is the identity. -/
@[simp]
theorem const_id (X : Series C) : (const (𝟙 X.obj) : X ⟶ X) = 𝟙 X :=
  rfl

/-- The composite of two constant series is constant. -/
theorem const_comp_const (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) :
    (const f : X ⟶ Y) ≫ (const g : Y ⟶ Z) = const (f ≫ g) := by
  ext n
  cases n <;> simp

/-- The constant series of an isomorphism. -/
@[simps]
def constIso (e : X.obj ≅ Y.obj) : X ≅ Y where
  hom := const e.hom
  inv := const e.inv
  hom_inv_id := by rw [const_comp_const, e.hom_inv_id, const_id]
  inv_hom_id := by rw [const_comp_const, e.inv_hom_id, const_id]

/-! ### Linearity -/

/-- A series and its coefficients. -/
def coeffEquiv (X Y : Series C) : (X ⟶ Y) ≃ (ℕ → (X.obj ⟶ Y.obj)) where
  toFun := Hom.coeff
  invFun := Hom.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance preadditive : Preadditive (Series C) where
  homGroup X Y := (coeffEquiv X Y).addCommGroup
  add_comp _ _ _ f f' g := hom_ext fun n => by
    change ∑ p ∈ antidiagonal n, (f.coeff p.1 + f'.coeff p.1) ≫ g.coeff p.2 =
      ∑ p ∈ antidiagonal n, f.coeff p.1 ≫ g.coeff p.2 +
        ∑ p ∈ antidiagonal n, f'.coeff p.1 ≫ g.coeff p.2
    simp [sum_add_distrib]
  comp_add _ _ _ f g g' := hom_ext fun n => by
    change ∑ p ∈ antidiagonal n, f.coeff p.1 ≫ (g.coeff p.2 + g'.coeff p.2) =
      ∑ p ∈ antidiagonal n, f.coeff p.1 ≫ g.coeff p.2 +
        ∑ p ∈ antidiagonal n, f.coeff p.1 ≫ g'.coeff p.2
    simp [sum_add_distrib]

/-- The coefficients of a sum. -/
@[simp]
theorem coeff_add (f g : X ⟶ Y) (n : ℕ) : (f + g).coeff n = f.coeff n + g.coeff n :=
  rfl

/-- The coefficients of zero. -/
@[simp]
theorem coeff_zero (n : ℕ) : Hom.coeff (0 : X ⟶ Y) n = 0 :=
  rfl

/-- The coefficients of a difference. -/
@[simp]
theorem coeff_sub (f g : X ⟶ Y) (n : ℕ) : (f - g).coeff n = f.coeff n - g.coeff n :=
  rfl

variable {k : Type*} [CommRing k] [Linear k C]

instance linear : Linear k (Series C) where
  homModule X Y := (coeffEquiv X Y).module k
  smul_comp _ _ _ a f g := hom_ext fun n => by
    change ∑ p ∈ antidiagonal n, (a • f.coeff p.1) ≫ g.coeff p.2 =
      a • ∑ p ∈ antidiagonal n, f.coeff p.1 ≫ g.coeff p.2
    simp [smul_sum]
  comp_smul _ _ _ f a g := hom_ext fun n => by
    change ∑ p ∈ antidiagonal n, f.coeff p.1 ≫ (a • g.coeff p.2) =
      a • ∑ p ∈ antidiagonal n, f.coeff p.1 ≫ g.coeff p.2
    simp [smul_sum]

/-- The coefficients of a multiple. -/
@[simp]
theorem coeff_smul (a : k) (f : X ⟶ Y) (n : ℕ) : (a • f).coeff n = a • f.coeff n :=
  rfl

variable (k) in
/-- Multiplication of a series by `ħ`. -/
def shift (X Y : Series C) : (X ⟶ Y) →ₗ[k] (X ⟶ Y) where
  toFun f := ⟨fun n => n.casesOn 0 f.coeff⟩
  map_add' f g := by
    ext n
    cases n <;> simp
  map_smul' a f := by
    ext n
    cases n <;> simp

/-- The constant term of a multiple of `ħ`. -/
@[simp]
theorem coeff_shift_zero (f : X ⟶ Y) : (shift k X Y f).coeff 0 = 0 :=
  rfl

/-- Multiplication by `ħ` shifts the coefficients. -/
@[simp]
theorem coeff_shift_succ (f : X ⟶ Y) (n : ℕ) : (shift k X Y f).coeff (n + 1) = f.coeff n :=
  rfl

/-- Multiplication by `ħ` commutes with composition on the left. -/
theorem shift_comp (f : X ⟶ Y) (g : Y ⟶ Z) : shift k X Y f ≫ g = shift k X Z (f ≫ g) := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [coeff_comp, Nat.sum_antidiagonal_succ]

/-- Multiplication by `ħ` commutes with composition on the right. -/
theorem comp_shift (f : X ⟶ Y) (g : Y ⟶ Z) : f ≫ shift k Y Z g = shift k X Z (f ≫ g) := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [coeff_comp, Nat.sum_antidiagonal_succ']

/-- The category of formal series is linear over the polynomials: the variable acts as `ħ`. -/
instance polynomialLinear : Linear k[X] (Series C) :=
  EtingofKazhdan.polynomialLinear (shift k) shift_comp comp_shift

/-- The variable of the polynomial ring acts by the shift. -/
theorem X_smul (f : X ⟶ Y) : (Polynomial.X : k[X]) • f = shift k X Y f :=
  polynomialLinear_X_smul (shift k) shift_comp comp_shift f

/-- `ħ` is not a zero divisor. -/
theorem eq_zero_of_X_smul {f : X ⟶ Y} (h : (Polynomial.X : k[X]) • f = 0) : f = 0 := by
  ext n
  simpa [X_smul] using congrArg (fun g : X ⟶ Y => g.coeff (n + 1)) h

/-! ### Inverses -/

/-- The coefficients of a right inverse of a series whose constant term is an isomorphism. -/
def rightInv (f : X ⟶ Y) [IsIso (f.coeff 0)] : ℕ → (Y.obj ⟶ X.obj)
  | 0 => inv (f.coeff 0)
  | n + 1 => -(inv (f.coeff 0) ≫ ∑ i : Fin (n + 1), f.coeff (n + 1 - i) ≫ rightInv f i)
decreasing_by exact i.2

/-- A series whose constant term is an isomorphism has a right inverse. -/
theorem comp_rightInv (f : X ⟶ Y) [IsIso (f.coeff 0)] : f ≫ ⟨rightInv f⟩ = 𝟙 X := by
  ext n
  cases n with
  | zero => simp [rightInv]
  | succ n =>
    have h : ∑ i : Fin (n + 1), f.coeff (n + 1 - i) ≫ rightInv f i =
        ∑ p ∈ antidiagonal n, f.coeff (p.1 + 1) ≫ rightInv f p.2 := by
      rw [← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Fin.sum_univ_eq_sum_range (fun i => f.coeff (n + 1 - i) ≫ rightInv f i)]
      refine sum_congr rfl fun i hi => ?_
      rw [Nat.sub_add_comm (Nat.lt_succ_iff.1 (mem_range.1 hi))]
      rfl
    rw [coeff_comp, Nat.sum_antidiagonal_succ]
    change f.coeff 0 ≫ rightInv f (n + 1) + _ = (const (𝟙 X.obj) : X ⟶ X).coeff (n + 1)
    rw [rightInv, h, Preadditive.comp_neg, IsIso.hom_inv_id_assoc, coeff_const_succ]
    exact neg_add_cancel _

/-- A series whose constant term is an isomorphism is an isomorphism. -/
theorem isIso_of_coeff_zero (f : X ⟶ Y) [IsIso (f.coeff 0)] : IsIso f := by
  have : IsIso (Hom.coeff (⟨rightInv f⟩ : Y ⟶ X) 0) := by
    change IsIso (rightInv f 0)
    rw [rightInv]
    infer_instance
  obtain ⟨g, h, f', h'⟩ : ∃ g : Y ⟶ X, f ≫ g = 𝟙 X ∧ ∃ f' : X ⟶ Y, g ≫ f' = 𝟙 Y :=
    ⟨⟨rightInv f⟩, comp_rightInv f, _, comp_rightInv _⟩
  refine ⟨g, h, ?_⟩
  rw [← Category.comp_id f, ← h', reassoc_of% h, h']

/-! ### The tensor product -/

variable [MonoidalCategory C]

instance monoidalCategoryStruct : MonoidalCategoryStruct (Series C) where
  tensorObj X Y := ⟨X.obj ⊗ Y.obj⟩
  whiskerLeft X _ _ f := ⟨fun n => X.obj ◁ f.coeff n⟩
  whiskerRight f Y := ⟨fun n => f.coeff n ▷ Y.obj⟩
  tensorUnit := ⟨𝟙_ C⟩
  associator X Y Z := constIso (α_ X.obj Y.obj Z.obj)
  leftUnitor X := constIso (λ_ X.obj)
  rightUnitor X := constIso (ρ_ X.obj)

/-- The coefficients of a series, whiskered on the left. -/
@[simp]
theorem coeff_whiskerLeft (X : Series C) {Y Z : Series C} (f : Y ⟶ Z) (n : ℕ) :
    (X ◁ f).coeff n = X.obj ◁ f.coeff n :=
  rfl

/-- The coefficients of a series, whiskered on the right. -/
@[simp]
theorem coeff_whiskerRight {Y Z : Series C} (f : Y ⟶ Z) (X : Series C) (n : ℕ) :
    (f ▷ X).coeff n = f.coeff n ▷ X.obj :=
  rfl

/-- Whiskerings on the two sides commute. -/
@[reassoc]
theorem whiskerLeft_comp_whiskerRight {W : Series C} (f : W ⟶ X) (g : Y ⟶ Z) :
    W ◁ g ≫ f ▷ Z = f ▷ Y ≫ X ◁ g := by
  ext n
  simp only [coeff_whiskerLeft, coeff_whiskerRight, coeff_comp, whisker_exchange]
  rw [← Nat.sum_antidiagonal_swap]
  rfl

variable [MonoidalPreadditive C]

/-- Whiskering a constant series on the left. -/
theorem whiskerLeft_const (X : Series C) (f : Y.obj ⟶ Z.obj) :
    X ◁ (const f : Y ⟶ Z) = const (X.obj ◁ f) := by
  ext n
  cases n <;> simp

/-- Whiskering a constant series on the right. -/
theorem const_whiskerRight (f : Y.obj ⟶ Z.obj) (X : Series C) :
    (const f : Y ⟶ Z) ▷ X = const (f ▷ X.obj) := by
  ext n
  cases n <;> simp

/-- Whiskering a composite on the left. -/
theorem whiskerLeft_comp (W : Series C) (f : X ⟶ Y) (g : Y ⟶ Z) :
    W ◁ (f ≫ g) = W ◁ f ≫ W ◁ g := by
  ext n
  simp only [coeff_whiskerLeft, coeff_comp, ← MonoidalCategory.whiskerLeft_comp]
  exact map_sum (tensorLeft W.obj).mapAddHom _ _

/-- Whiskering a composite on the right. -/
theorem comp_whiskerRight (f : X ⟶ Y) (g : Y ⟶ Z) (W : Series C) :
    (f ≫ g) ▷ W = f ▷ W ≫ g ▷ W := by
  ext n
  simp only [coeff_whiskerRight, coeff_comp, ← MonoidalCategory.comp_whiskerRight]
  exact map_sum (tensorRight W.obj).mapAddHom _ _

instance monoidalCategory : MonoidalCategory (Series C) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := by
    change (const (𝟙 X.obj) : X ⟶ X) ▷ Y ≫ X ◁ (const (𝟙 Y.obj) : Y ⟶ Y) = const (𝟙 _)
    rw [const_whiskerRight, whiskerLeft_const, const_comp_const]
    exact congrArg const
      ((tensorHom_def _ _).symm.trans (MonoidalCategory.id_tensorHom_id X.obj Y.obj))
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ := by
    change (f₁ ▷ X₂ ≫ Y₁ ◁ f₂) ≫ g₁ ▷ Y₂ ≫ Z₁ ◁ g₂ = (f₁ ≫ g₁) ▷ X₂ ≫ Z₁ ◁ (f₂ ≫ g₂)
    rw [whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.assoc,
      whiskerLeft_comp_whiskerRight_assoc]
  whiskerLeft_id X Y :=
    (whiskerLeft_const X (𝟙 Y.obj)).trans (congrArg const (MonoidalCategory.whiskerLeft_id _ _))
  id_whiskerRight X Y :=
    (const_whiskerRight (𝟙 X.obj) Y).trans (congrArg const (MonoidalCategory.id_whiskerRight _ _))
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    change ((f₁ ▷ X₂ ≫ Y₁ ◁ f₂) ▷ X₃ ≫ (Y₁ ⊗ Y₂) ◁ f₃) ≫ const (α_ Y₁.obj Y₂.obj Y₃.obj).hom =
      const (α_ X₁.obj X₂.obj X₃.obj).hom ≫ f₁ ▷ (X₂ ⊗ X₃) ≫ Y₁ ◁ (f₂ ▷ X₃ ≫ Y₂ ◁ f₃)
    have h₁ : (f₁ ▷ X₂) ▷ X₃ ≫ const (α_ Y₁.obj X₂.obj X₃.obj).hom =
        const (α_ X₁.obj X₂.obj X₃.obj).hom ≫ f₁ ▷ (X₂ ⊗ X₃) := by
      ext n
      rw [coeff_comp_const, coeff_const_comp]
      exact associator_naturality_left _ _ _
    have h₂ : (Y₁ ◁ f₂) ▷ X₃ ≫ const (α_ Y₁.obj Y₂.obj X₃.obj).hom =
        const (α_ Y₁.obj X₂.obj X₃.obj).hom ≫ Y₁ ◁ (f₂ ▷ X₃) := by
      ext n
      rw [coeff_comp_const, coeff_const_comp]
      exact associator_naturality_middle _ _ _
    have h₃ : (Y₁ ⊗ Y₂) ◁ f₃ ≫ const (α_ Y₁.obj Y₂.obj Y₃.obj).hom =
        const (α_ Y₁.obj Y₂.obj X₃.obj).hom ≫ Y₁ ◁ (Y₂ ◁ f₃) := by
      ext n
      rw [coeff_comp_const, coeff_const_comp]
      exact associator_naturality_right _ _ _
    rw [comp_whiskerRight, whiskerLeft_comp, Category.assoc, Category.assoc, h₃, reassoc_of% h₂,
      reassoc_of% h₁]
  leftUnitor_naturality f := by
    ext n
    exact (coeff_comp_const _ _ n).trans
      ((leftUnitor_naturality _).trans (coeff_const_comp _ _ n).symm)
  rightUnitor_naturality f := by
    ext n
    exact (coeff_comp_const _ _ n).trans
      ((rightUnitor_naturality _).trans (coeff_const_comp _ _ n).symm)
  pentagon W X Y Z := by
    change const (α_ W.obj X.obj Y.obj).hom ▷ Z ≫ const (α_ W.obj (X.obj ⊗ Y.obj) Z.obj).hom ≫
        W ◁ const (α_ X.obj Y.obj Z.obj).hom =
      const (α_ (W.obj ⊗ X.obj) Y.obj Z.obj).hom ≫ const (α_ W.obj X.obj (Y.obj ⊗ Z.obj)).hom
    rw [const_whiskerRight, whiskerLeft_const, const_comp_const, const_comp_const,
      const_comp_const]
    exact congrArg const (MonoidalCategory.pentagon _ _ _ _)
  triangle X Y := by
    change const (α_ X.obj (𝟙_ C) Y.obj).hom ≫ X ◁ const (λ_ Y.obj).hom = const (ρ_ X.obj).hom ▷ Y
    rw [const_whiskerRight, whiskerLeft_const, const_comp_const]
    exact congrArg const (MonoidalCategory.triangle _ _)

instance monoidalPreadditive : MonoidalPreadditive (Series C) where
  whiskerLeft_zero := by
    intros
    ext n
    simp
  zero_whiskerRight := by
    intros
    ext n
    simp
  whiskerLeft_add _ _ := by
    ext n
    simp
  add_whiskerRight _ _ := by
    ext n
    simp

instance monoidalLinear [MonoidalLinear k C] : MonoidalLinear k (Series C) where
  whiskerLeft_smul _ _ _ _ _ := by
    ext n
    simp
  smul_whiskerRight _ _ _ _ _ := by
    ext n
    simp

instance monoidalLinear_polynomial [MonoidalLinear k C] : MonoidalLinear k[X] (Series C) :=
  monoidalLinear_polynomialLinear (shift k) shift_comp comp_shift
    (fun X _ _ f => by
      ext n
      cases n <;> simp)
    (fun f X => by
      ext n
      cases n <;> simp)

instance braidedCategory [BraidedCategory C] : BraidedCategory (Series C) where
  braiding X Y := constIso (β_ X.obj Y.obj)
  braiding_naturality_right X {Y Z} f := by
    ext n
    rw [constIso_hom, constIso_hom, coeff_comp_const, coeff_const_comp]
    exact BraidedCategory.braiding_naturality_right _ _
  braiding_naturality_left f Z := by
    ext n
    rw [constIso_hom, constIso_hom, coeff_comp_const, coeff_const_comp]
    exact BraidedCategory.braiding_naturality_left _ _
  hexagon_forward X Y Z := by
    change const (α_ X.obj Y.obj Z.obj).hom ≫ const (β_ X.obj (Y.obj ⊗ Z.obj)).hom ≫
        const (α_ Y.obj Z.obj X.obj).hom =
      const (β_ X.obj Y.obj).hom ▷ Z ≫ const (α_ Y.obj X.obj Z.obj).hom ≫
        Y ◁ const (β_ X.obj Z.obj).hom
    rw [const_whiskerRight, whiskerLeft_const, const_comp_const, const_comp_const,
      const_comp_const, const_comp_const]
    exact congrArg const (BraidedCategory.hexagon_forward _ _ _)
  hexagon_reverse X Y Z := by
    change const (α_ X.obj Y.obj Z.obj).inv ≫ const (β_ (X.obj ⊗ Y.obj) Z.obj).hom ≫
        const (α_ Z.obj X.obj Y.obj).inv =
      X ◁ const (β_ Y.obj Z.obj).hom ≫ const (α_ X.obj Z.obj Y.obj).inv ≫
        const (β_ X.obj Z.obj).hom ▷ Y
    rw [const_whiskerRight, whiskerLeft_const, const_comp_const, const_comp_const,
      const_comp_const, const_comp_const]
    exact congrArg const (BraidedCategory.hexagon_reverse _ _ _)

instance symmetricCategory [SymmetricCategory C] : SymmetricCategory (Series C) where
  symmetry X Y :=
    (const_comp_const _ _).trans (congrArg const (SymmetricCategory.symmetry X.obj Y.obj))

variable (C) in
/-- The functor of constant terms. -/
@[simps]
def constantTerm : Series C ⥤ C where
  obj X := X.obj
  map f := f.coeff 0

end Category

end Series

end FurtherTheorems.EtingofKazhdan

end
