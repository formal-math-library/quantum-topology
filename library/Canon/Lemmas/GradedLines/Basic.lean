import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum

/-!
# Graded lines with a bicharacter braiding

For an additive commutative monoid `A`, a commutative ring `k` and a bicharacter
`χ : A × A → kˣ`, the category of `A`-graded lines has the elements of `A` as objects; the
morphisms `a ⟶ b` are the scalars of `k` when `a = b` and only `0` otherwise. The tensor
product adds degrees and multiplies scalars, and the braiding of `a` and `b` is the scalar
`χ a b`. It is the full subcategory of one-dimensional homogeneous objects in the category of
`A`-graded `k`-modules with the braiding given by `χ`, in skeletal form: a `k`-linear braided
monoidal category that is symmetric exactly when `χ a b * χ b a = 1`.

It serves as a model in which the braid group representations are explicit scalars.

The last part gives the bicharacter `(a, b) ↦ q ^ (a * b)` on the integers, for a unit `q`, and
the two rational cases used as models: `q = 2`, of infinite order, and `q = -1`, the Koszul sign
rule.
-/

namespace GradedLines

open CategoryTheory MonoidalCategory

universe u w

variable {A : Type u} [AddCommMonoid A] {k : Type w} [CommRing k]

/-- The category of `A`-graded lines over `k` with braiding the bicharacter `χ`; an object is
given by its degree, an element of `A`. -/
@[ext]
structure Lines (χ : A →+ A →+ Additive kˣ) where
  /-- The degree of the line. -/
  deg : A

variable {χ : A →+ A →+ Additive kˣ}

/-- The object of degree `a`. -/
abbrev Lines.of (χ : A →+ A →+ Additive kˣ) (a : A) : Lines χ := ⟨a⟩

@[simp]
theorem Lines.deg_of (a : A) : (Lines.of χ a).deg = a := rfl

/-- The scalars that are morphisms from the line of degree `a` to the line of degree `b`: all of
`k` if `a = b`, and only `0` otherwise. -/
def homSubmodule (k : Type w) [CommRing k] (a b : A) : Submodule k k where
  carrier := {x | a ≠ b → x = 0}
  add_mem' := fun hx hy h => by rw [hx h, hy h, add_zero]
  zero_mem' := fun _ => rfl
  smul_mem' := fun c _ hx h => by rw [hx h, smul_zero]

omit [AddCommMonoid A] in
theorem mem_homSubmodule {a b : A} {x : k} : x ∈ homSubmodule k a b ↔ (a ≠ b → x = 0) := Iff.rfl

instance : Category (Lines χ) where
  Hom a b := homSubmodule k a.deg b.deg
  id _ := ⟨1, fun h => absurd rfl h⟩
  comp {a b c} f g := ⟨f.1 * g.1, fun h => by
    by_cases hab : a.deg = b.deg
    · rw [g.2 (fun hbc => h (hab.trans hbc)), mul_zero]
    · rw [f.2 hab, zero_mul]⟩
  id_comp f := Subtype.ext (one_mul _)
  comp_id f := Subtype.ext (mul_one _)
  assoc f g h := Subtype.ext (mul_assoc _ _ _)

/-- The scalar of a morphism of graded lines. -/
def Lines.scalar {X Y : Lines χ} (f : X ⟶ Y) : k := f.1

/-- The morphism between lines of equal degree given by a scalar. -/
def Lines.ofScalar {X Y : Lines χ} (h : X.deg = Y.deg) (x : k) : X ⟶ Y := ⟨x, fun h' => absurd h h'⟩

@[ext]
theorem Lines.hom_ext {X Y : Lines χ} {f g : X ⟶ Y} (h : Lines.scalar f = Lines.scalar g) :
    f = g := Subtype.ext h

@[simp]
theorem Lines.scalar_id (X : Lines χ) : Lines.scalar (𝟙 X) = 1 := rfl

@[simp]
theorem Lines.scalar_comp {X Y Z : Lines χ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Lines.scalar (f ≫ g) = Lines.scalar f * Lines.scalar g := rfl

@[simp]
theorem Lines.scalar_ofScalar {X Y : Lines χ} (h : X.deg = Y.deg) (x : k) :
    Lines.scalar (Lines.ofScalar h x) = x := rfl

theorem Lines.scalar_eq_zero {X Y : Lines χ} (f : X ⟶ Y) (h : X.deg ≠ Y.deg) :
    Lines.scalar f = 0 := f.2 h

/-- The isomorphism between lines of equal degree given by a unit. -/
def Lines.isoOfUnit {X Y : Lines χ} (h : X.deg = Y.deg) (x : kˣ) : X ≅ Y where
  hom := Lines.ofScalar h x
  inv := Lines.ofScalar h.symm (x⁻¹ : kˣ)
  hom_inv_id := Lines.hom_ext (by simp)
  inv_hom_id := Lines.hom_ext (by simp)

@[simp]
theorem Lines.scalar_isoOfUnit_hom {X Y : Lines χ} (h : X.deg = Y.deg) (x : kˣ) :
    Lines.scalar (Lines.isoOfUnit h x).hom = x := rfl

@[simp]
theorem Lines.scalar_isoOfUnit_inv {X Y : Lines χ} (h : X.deg = Y.deg) (x : kˣ) :
    Lines.scalar (Lines.isoOfUnit h x).inv = (x⁻¹ : kˣ) := rfl

/-- The unit scalar of an automorphism of a graded line, as a group homomorphism. -/
def Lines.autUnit (Y : Lines χ) : Aut Y →* kˣ where
  toFun g := ⟨Lines.scalar g.hom, Lines.scalar g.inv,
    by rw [← Lines.scalar_comp, g.hom_inv_id, Lines.scalar_id],
    by rw [← Lines.scalar_comp, g.inv_hom_id, Lines.scalar_id]⟩
  map_one' := Units.ext rfl
  map_mul' g h := Units.ext (mul_comm _ _)

@[simp]
theorem Lines.autUnit_val (Y : Lines χ) (g : Aut Y) :
    (Lines.autUnit Y g : k) = Lines.scalar g.hom := rfl

/-- An automorphism of a graded line is determined by its scalar. -/
theorem Lines.autUnit_injective (Y : Lines χ) : Function.Injective (Lines.autUnit Y) := by
  intro g h hgh
  apply Iso.ext
  apply Lines.hom_ext
  exact congrArg Units.val hgh

/-- The automorphism of a graded line given by a unit scalar. -/
def Lines.autOfUnit (Y : Lines χ) (x : kˣ) : Aut Y := Lines.isoOfUnit rfl x

@[simp]
theorem Lines.autUnit_autOfUnit (Y : Lines χ) (x : kˣ) :
    Lines.autUnit Y (Lines.autOfUnit Y x) = x := Units.ext rfl

/-- The unit scalar is a bijection from the automorphisms of a graded line to the units. -/
theorem Lines.autUnit_surjective (Y : Lines χ) : Function.Surjective (Lines.autUnit Y) :=
  fun x => ⟨Lines.autOfUnit Y x, Lines.autUnit_autOfUnit Y x⟩

instance : MonoidalCategoryStruct (Lines χ) where
  tensorObj X Y := ⟨X.deg + Y.deg⟩
  whiskerLeft X {Y Z} f := ⟨f.1, fun h => f.2 fun hYZ => h (congrArg (X.deg + ·) hYZ)⟩
  whiskerRight {X Y} f Z := ⟨f.1, fun h => f.2 fun hXY => h (congrArg (· + Z.deg) hXY)⟩
  tensorHom {X Y Z W} f g := ⟨f.1 * g.1, fun h => by
    by_cases hXY : X.deg = Y.deg
    · rw [g.2 (fun hZW => h (congrArg₂ (· + ·) hXY hZW)), mul_zero]
    · rw [f.2 hXY, zero_mul]⟩
  tensorUnit := ⟨0⟩
  associator X Y Z := Lines.isoOfUnit (add_assoc X.deg Y.deg Z.deg) 1
  leftUnitor X := Lines.isoOfUnit (zero_add X.deg) 1
  rightUnitor X := Lines.isoOfUnit (add_zero X.deg) 1

@[simp]
theorem Lines.deg_tensor (X Y : Lines χ) : (X ⊗ Y).deg = X.deg + Y.deg := rfl

@[simp]
theorem Lines.deg_unit : (𝟙_ (Lines χ)).deg = 0 := rfl

@[simp]
theorem Lines.scalar_whiskerLeft (X : Lines χ) {Y Z : Lines χ} (f : Y ⟶ Z) :
    Lines.scalar (X ◁ f) = Lines.scalar f := rfl

@[simp]
theorem Lines.scalar_whiskerRight {X Y : Lines χ} (f : X ⟶ Y) (Z : Lines χ) :
    Lines.scalar (f ▷ Z) = Lines.scalar f := rfl

@[simp]
theorem Lines.scalar_tensorHom {X Y Z W : Lines χ} (f : X ⟶ Y) (g : Z ⟶ W) :
    Lines.scalar (f ⊗ₘ g) = Lines.scalar f * Lines.scalar g := rfl

@[simp]
theorem Lines.scalar_associator_hom (X Y Z : Lines χ) : Lines.scalar (α_ X Y Z).hom = 1 := rfl

@[simp]
theorem Lines.scalar_associator_inv (X Y Z : Lines χ) : Lines.scalar (α_ X Y Z).inv = 1 := by
  change ((1⁻¹ : kˣ) : k) = 1
  simp

@[simp]
theorem Lines.scalar_leftUnitor_hom (X : Lines χ) : Lines.scalar (λ_ X).hom = 1 := rfl

@[simp]
theorem Lines.scalar_leftUnitor_inv (X : Lines χ) : Lines.scalar (λ_ X).inv = 1 := by
  change ((1⁻¹ : kˣ) : k) = 1
  simp

@[simp]
theorem Lines.scalar_rightUnitor_hom (X : Lines χ) : Lines.scalar (ρ_ X).hom = 1 := rfl

@[simp]
theorem Lines.scalar_rightUnitor_inv (X : Lines χ) : Lines.scalar (ρ_ X).inv = 1 := by
  change ((1⁻¹ : kˣ) : k) = 1
  simp

instance : MonoidalCategory (Lines χ) where
  tensorHom_def f g := Lines.hom_ext (by simp)
  id_tensorHom_id X Y := Lines.hom_ext (by simp)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Lines.hom_ext (by simp; ring)
  whiskerLeft_id X Y := Lines.hom_ext (by simp)
  id_whiskerRight X Y := Lines.hom_ext (by simp)
  associator_naturality f₁ f₂ f₃ := Lines.hom_ext (by simp; ring)
  leftUnitor_naturality f := Lines.hom_ext (by simp)
  rightUnitor_naturality f := Lines.hom_ext (by simp)
  pentagon W X Y Z := Lines.hom_ext (by simp)
  triangle X Y := Lines.hom_ext (by simp)

/-- The value of the bicharacter on two degrees, as a unit of `k`. -/
def braidUnit (χ : A →+ A →+ Additive kˣ) (a b : A) : kˣ := (χ a b).toMul

theorem braidUnit_add_left (a b c : A) :
    braidUnit χ (a + b) c = braidUnit χ a c * braidUnit χ b c := by
  simp [braidUnit]

theorem braidUnit_add_right (a b c : A) :
    braidUnit χ a (b + c) = braidUnit χ a b * braidUnit χ a c := by
  simp [braidUnit]

instance : BraidedCategory (Lines χ) where
  braiding X Y := Lines.isoOfUnit (add_comm X.deg Y.deg) (braidUnit χ X.deg Y.deg)
  braiding_naturality_right X {Y Z} f := Lines.hom_ext (by
    by_cases h : Y.deg = Z.deg
    · simp [h, mul_comm]
    · simp [Lines.scalar_eq_zero f h])
  braiding_naturality_left {X Y} f Z := Lines.hom_ext (by
    by_cases h : X.deg = Y.deg
    · simp [h, mul_comm]
    · simp [Lines.scalar_eq_zero f h])
  hexagon_forward X Y Z := Lines.hom_ext (by
    simp [braidUnit_add_right])
  hexagon_reverse X Y Z := Lines.hom_ext (by
    simp [braidUnit_add_left, mul_comm])

@[simp]
theorem Lines.scalar_braiding_hom (X Y : Lines χ) :
    Lines.scalar (β_ X Y).hom = braidUnit χ X.deg Y.deg := rfl

@[simp]
theorem Lines.scalar_braiding_inv (X Y : Lines χ) :
    Lines.scalar (β_ X Y).inv = ((braidUnit χ X.deg Y.deg)⁻¹ : kˣ) := rfl

instance : Preadditive (Lines χ) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSubmodule k X.deg Y.deg))
  add_comp _ _ _ _ _ _ := Lines.hom_ext (add_mul _ _ _)
  comp_add _ _ _ _ _ _ := Lines.hom_ext (mul_add _ _ _)

instance : Linear k (Lines χ) where
  homModule X Y := inferInstanceAs (Module k (homSubmodule k X.deg Y.deg))
  smul_comp X Y Z r f g := Lines.hom_ext (by
    change (r • f.1) * g.1 = r • (f.1 * g.1)
    rw [smul_mul_assoc])
  comp_smul X Y Z f r g := Lines.hom_ext (by
    change f.1 * (r • g.1) = r • (f.1 * g.1)
    rw [mul_smul_comm])

@[simp]
theorem Lines.scalar_zero (X Y : Lines χ) : Lines.scalar (0 : X ⟶ Y) = 0 := rfl

@[simp]
theorem Lines.scalar_add {X Y : Lines χ} (f g : X ⟶ Y) :
    Lines.scalar (f + g) = Lines.scalar f + Lines.scalar g := rfl

@[simp]
theorem Lines.scalar_smul {X Y : Lines χ} (r : k) (f : X ⟶ Y) :
    Lines.scalar (r • f) = r * Lines.scalar f := rfl

instance : MonoidalPreadditive (Lines χ) where
  whiskerLeft_zero := Lines.hom_ext (by simp)
  zero_whiskerRight := Lines.hom_ext (by simp)
  whiskerLeft_add _ _ := Lines.hom_ext (by simp)
  add_whiskerRight _ _ := Lines.hom_ext (by simp)

instance : MonoidalLinear k (Lines χ) where
  whiskerLeft_smul _ _ _ _ _ := Lines.hom_ext (by simp)
  smul_whiskerRight _ _ _ _ _ := Lines.hom_ext (by simp)

end GradedLines

namespace GradedLines

universe w

variable {k : Type w} [CommRing k]

/-- The bicharacter `(a, b) ↦ q ^ (a * b)` on the integers. -/
def intBichar (q : kˣ) : ℤ →+ ℤ →+ Additive kˣ :=
  AddMonoidHom.mk'
    (fun a => AddMonoidHom.mk' (fun b => Additive.ofMul (q ^ (a * b)))
      (fun b c => by rw [mul_add, zpow_add, ofMul_mul]))
    (fun a b => AddMonoidHom.ext fun c => by
      change Additive.ofMul (q ^ ((a + b) * c)) =
        Additive.ofMul (q ^ (a * c)) + Additive.ofMul (q ^ (b * c))
      rw [add_mul, zpow_add, ofMul_mul])

@[simp]
theorem braidUnit_intBichar (q : kˣ) (a b : ℤ) : braidUnit (intBichar q) a b = q ^ (a * b) := rfl

/-- The rational unit `2`. -/
def ratTwo : ℚˣ := Units.mk0 2 (by norm_num)

/-- The rational unit `-1`. -/
def ratNegOne : ℚˣ := -1

@[simp]
theorem ratTwo_val : (ratTwo : ℚ) = 2 := rfl

@[simp]
theorem ratNegOne_val : (ratNegOne : ℚ) = -1 := rfl

/-- The rational unit `2` has infinite order. -/
theorem not_isOfFinOrder_ratTwo : ¬ IsOfFinOrder ratTwo := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  have h2 : (2 : ℚ) ^ n = 1 := by
    have := congrArg Units.val h
    simpa using this
  have h3 : (1 : ℚ) < 2 ^ n := one_lt_pow₀ (by norm_num) hn.ne'
  rw [h2] at h3
  exact lt_irrefl _ h3

/-- Every integer power of the rational unit `-1` has finite order. -/
theorem isOfFinOrder_ratNegOne_zpow (m : ℤ) : IsOfFinOrder (ratNegOne ^ m) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨2, by norm_num, ?_⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
  simp [ratNegOne]

end GradedLines
