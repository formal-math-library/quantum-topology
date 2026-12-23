import Canon.Lemmas.FrobeniusSchur.PointedCenter
import Mathlib.Algebra.Field.ZMod

/-!
# The pointed category of `ℤ/12` over the field with thirteen elements

A small pivotal category in which generalized Frobenius–Schur indicators can be computed by
evaluation: the pointed category of the group `ℤ/12` over `ℤ/13`, with the trivial bicharacter
and the pivotal structure `Thirteen.pivotal` whose pivotal isomorphism at the object of degree
`x` has scalar `3^x = 2^(4x)`.  The object `Thirteen.centerObj g` of its centre is the object of
degree `g` with the half-braidings of scalar `2^x`.

* `Thirteen.genIndicator_centerObj_obj`: `ν^{(g,χ)}_{m,l}(x)` for the object `x` of degree `h`
  is `(3^h 2^h)^{-l}` when `g = m • h` and zero otherwise.
* `Thirteen.genIndicator_tensorUnit_obj`: at the unit object of the centre the indicator is
  `(3^h)^{-l}` when `m • h = 0` and zero otherwise.
* `Thirteen.indicator_obj`: the Frobenius–Schur indicator `ν_n(x)`, for `n ≥ 1`, is `(3^h)⁻¹`
  when `n • h = 0` and zero otherwise.

The instances `Thirteen.fact_prime` and `Thirteen.pivotal` are not global: a file that uses the
example declares them as local instances.
-/

namespace FrobeniusSchur

namespace Thirteen

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed BraidRep

/-- Thirteen is a prime number. -/
theorem fact_prime : Fact (Nat.Prime 13) := ⟨by decide⟩

attribute [local instance] fact_prime

/-- The unit `2` of `ℤ/13`, a generator of the group of units. -/
def two : (ZMod 13)ˣ := ⟨2, 7, by decide, by decide⟩

/-- The trivial bicharacter on `ℤ/12` with values in `ℤ/13`. -/
def bicharacter : Bicharacter (ZMod 12) (ZMod 13) where
  toFun _ _ := 1
  map_add_left := by decide
  map_add_right := by decide

/-- The character `x ↦ 2^x` of `ℤ/12` with values in `ℤ/13`. -/
def character (x : ZMod 12) : (ZMod 13)ˣ := two ^ x.val

/-- The character `x ↦ 3^x = 2^(4x)` of `ℤ/12` with values in `ℤ/13`. -/
def pivotalCharacter (x : ZMod 12) : (ZMod 13)ˣ := two ^ (4 * x.val)

/-- `character` is multiplicative. -/
theorem character_add : ∀ u v, character (u + v) = character u * character v := by decide

/-- `pivotalCharacter` is multiplicative. -/
theorem pivotalCharacter_add :
    ∀ u v, pivotalCharacter (u + v) = pivotalCharacter u * pivotalCharacter v := by
  decide

/-- The pivotal structure on the pointed category of `ℤ/12` over `ℤ/13` whose pivotal
isomorphism at the object of degree `x` has scalar `3^x`. -/
@[reducible] def pivotal : PivotalCategoryB (Pointed bicharacter) :=
  pivotalOfCharacter pivotalCharacter pivotalCharacter_add

attribute [local instance] pivotal

/-- The object of degree `x` of the pointed category of `ℤ/12` over `ℤ/13`. -/
def obj (x : ZMod 12) : Pointed bicharacter := ⟨x⟩

/-- The object of degree `g` with the half-braidings of scalar `2^x`, in the centre of the
pointed category of `ℤ/12` over `ℤ/13`. -/
def centerObj (g : ZMod 12) : Center (Pointed bicharacter) :=
  Pointed.centerObj g character character_add

/-- The generalized indicators of the example: `ν^{(g,χ)}_{m,l}(x)` for the object `x` of
degree `h` is the `(-l)`-th power of `3^h · 2^h` when `g = m • h`, and zero otherwise. -/
theorem genIndicator_centerObj_obj (g h : ZMod 12) (m l : ℤ) :
    genIndicator (ZMod 13) (centerObj g) (obj h) m l =
      if g = m • h then (((pivotalCharacter h * character h)⁻¹ ^ l : (ZMod 13)ˣ) : ZMod 13)
      else 0 := by
  rw [centerObj, FrobeniusSchur.genIndicator_centerObj]
  have hs : scalar (PivotalCategoryB.pivotalIso (obj h)).hom * ((character (obj h).deg :
      (ZMod 13)ˣ) : ZMod 13) = ((pivotalCharacter h * character h : (ZMod 13)ˣ) : ZMod 13) :=
    (Units.val_mul _ _).symm
  rw [hs, ← Units.val_inv_eq_inv_val, ← Units.val_zpow_eq_zpow_val]
  rfl

/-- The generalized indicators of the example at the unit object of the centre: `ν^𝟙_{m,l}(x)`
for the object `x` of degree `h` is the `(-l)`-th power of `3^h` when `m • h = 0`, and zero
otherwise. -/
theorem genIndicator_tensorUnit_obj (h : ZMod 12) (m l : ℤ) :
    genIndicator (ZMod 13) (𝟙_ (Center (Pointed bicharacter))) (obj h) m l =
      if m • h = 0 then (((pivotalCharacter h)⁻¹ ^ l : (ZMod 13)ˣ) : ZMod 13) else 0 := by
  rw [genIndicator_tensorUnit_pointed]
  have hs : scalar (PivotalCategoryB.pivotalIso (obj h)).hom =
      ((pivotalCharacter h : (ZMod 13)ˣ) : ZMod 13) := rfl
  rw [hs, ← Units.val_inv_eq_inv_val, ← Units.val_zpow_eq_zpow_val]
  rfl

/-- The Frobenius–Schur indicators of the example: for `n ≥ 1`, `ν_n(x)` for the object `x` of
degree `h` is the inverse of `3^h` when `n • h = 0`, and zero otherwise. -/
theorem indicator_obj (h : ZMod 12) (n : ℕ) :
    indicator (ZMod 13) (n + 1) (obj h) =
      if (n + 1) • h = 0 then (((pivotalCharacter h)⁻¹ : (ZMod 13)ˣ) : ZMod 13) else 0 := by
  rw [indicator_succ_pointed]
  have hs : scalar (PivotalCategoryB.pivotalIso (obj h)).hom =
      ((pivotalCharacter h : (ZMod 13)ˣ) : ZMod 13) := rfl
  rw [hs, ← Units.val_inv_eq_inv_val]
  rfl

end Thirteen

end FrobeniusSchur
