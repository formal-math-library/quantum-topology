/-
The integer powers of a character of a Hopf object.
-/
import Canon.Lemmas.Supplements.Kuperberg.TypedSystem

/-!
# The powers of a character of a Hopf object

A character of a Hopf object `H` is a form `α : H ⟶ 𝟙_ C` which respects products and units. For the
convolution product its powers `αᵐ` form a group, in which the antipode inverts.

## Main results

* `AdditionalLemmas.Hennings.formMul_formZPow`: the exponents are added.
* `AdditionalLemmas.Hennings.isMonHom_formZPow`: the powers of a character are characters.
* `AdditionalLemmas.Hennings.antipode_formZPow`: the antipode inverts the powers.
-/

open CategoryTheory MonoidalCategory Kuperberg FieldTheoryResults.Kuperberg
open Kuperberg.TypedIntegrals (formZPow)
open scoped MonObj ComonObj HopfObj

universe v u

namespace AdditionalLemmas.Hennings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {H : C}
  [HopfObj H] (α : H ⟶ 𝟙_ C) [IsMonHom α]

/-- A character as a unit of the convolution monoid of forms. -/
def characterUnit : (Conv H (𝟙_ C))ˣ where
  val := toConvForm α
  inv := toConvForm (𝒮 ≫ α)
  val_inv := by
    rw [← toConvForm_formMul, Supplements.TypedSystem.formMul_antipode, toConvForm_counit]
  inv_val := by
    rw [← toConvForm_formMul, Supplements.TypedSystem.antipode_formMul, toConvForm_counit]

/-- The integer powers of a character are those of the unit of the convolution monoid. -/
theorem toConvForm_formZPow (m : ℤ) :
    toConvForm (formZPow α m) = ((characterUnit α ^ m : (Conv H (𝟙_ C))ˣ) : Conv H (𝟙_ C)) := by
  obtain n | n := m
  · change toConvForm (formPow α n) = _
    rw [toConvForm_formPow, Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  · change toConvForm (formPow (𝒮 ≫ α) (n + 1)) = _
    rw [toConvForm_formPow, zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    rfl

/-- The exponents of the powers of a character are added. -/
theorem formMul_formZPow (m n : ℤ) :
    formMul (formZPow α m) (formZPow α n) = formZPow α (m + n) := by
  change toConvForm (formMul (formZPow α m) (formZPow α n)) = toConvForm (formZPow α (m + n))
  rw [toConvForm_formMul, toConvForm_formZPow, toConvForm_formZPow, toConvForm_formZPow,
    ← Units.val_mul, ← zpow_add]

omit [IsMonHom α] in
/-- The power `0` of a form is the counit. -/
@[simp]
theorem formZPow_zero : formZPow α 0 = ε := rfl

/-- The power `1` of a character. -/
@[simp]
theorem formZPow_one : formZPow α 1 = α := by
  change toConvForm (formZPow α 1) = toConvForm α
  rw [toConvForm_formZPow, zpow_one]
  rfl

/-- The power `-1` of a character is its composite with the antipode. -/
theorem formZPow_neg_one : formZPow α (-1) = 𝒮 ≫ α := by
  change toConvForm (formZPow α (-1)) = toConvForm (𝒮 ≫ α)
  rw [toConvForm_formZPow, zpow_neg_one]
  rfl

/-- The powers of a character are characters. -/
theorem isMonHom_formZPow (m : ℤ) : IsMonHom (formZPow α m) := by
  induction m using Int.induction_on with
  | zero => exact isMonHom_counit
  | succ i ih => rw [← formMul_formZPow, formZPow_one]; exact isMonHom_formMul _ _
  | pred i ih =>
    have := isMonHom_antipode_comp α
    rw [sub_eq_add_neg, ← formMul_formZPow, formZPow_neg_one]
    exact isMonHom_formMul _ _

/-- The antipode inverts the powers of a character. -/
theorem antipode_formZPow (m : ℤ) : (𝒮 : H ⟶ H) ≫ formZPow α m = formZPow α (-m) := by
  have := isMonHom_formZPow α m
  have h : toConvForm (𝒮 ≫ formZPow α m) * toConvForm (formZPow α m) = 1 := by
    rw [← toConvForm_formMul, Supplements.TypedSystem.antipode_formMul, toConvForm_counit]
  have h' : toConvForm (formZPow α m) * toConvForm (formZPow α (-m)) = 1 := by
    rw [← toConvForm_formMul, formMul_formZPow, add_neg_cancel, formZPow_zero, toConvForm_counit]
  exact left_inv_eq_right_inv (M := Conv H (𝟙_ C)) h h'

/-- Two opposite powers of a character, as right slices. -/
@[reassoc]
theorem rightSlice_formZPow_neg (m : ℤ) :
    rightSlice (formZPow α (-m)) ≫ rightSlice (formZPow α m) = 𝟙 H := by
  rw [rightSlice_comp_rightSlice, formMul_formZPow, add_neg_cancel, formZPow_zero,
    rightSlice_counit]

/-- Two opposite powers of a character, as left slices. -/
@[reassoc]
theorem leftSlice_formZPow_neg (m : ℤ) :
    leftSlice (formZPow α (-m)) ≫ leftSlice (formZPow α m) = 𝟙 H := by
  rw [leftSlice_comp_leftSlice, formMul_formZPow, neg_add_cancel, formZPow_zero, leftSlice_counit]

end AdditionalLemmas.Hennings
