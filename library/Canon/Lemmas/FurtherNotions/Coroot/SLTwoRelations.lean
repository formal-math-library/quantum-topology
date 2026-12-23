/-
A homomorphism out of `SL₂` of a field from two additive families and a multiplicative one.
-/
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# Homomorphisms out of `SL₂` of a field

Let `F` be a field with more than two elements.  Two additive families `U`, `V` and a multiplicative
family `T` in a group that satisfy the relations of the upper and the lower unitriangular and the
diagonal matrices come from a homomorphism out of `SL(2, F)`.  It sends the matrix with rows
`(a, b)` and `(c, d)` to `V (c / a) T a U (b / a)` if `a` is not zero.

## Main definitions

* `FurtherNotions.Coroot.Relations`: the relations.
* `FurtherNotions.Coroot.Relations.value`: the value of the homomorphism at a matrix.

## Main results

* `FurtherNotions.Coroot.Relations.value_of_snd`: the value by the second entry of the first row.
* `FurtherNotions.Coroot.Relations.value_mul`: the values are multiplicative.
-/

open Matrix MatrixGroups Matrix.SpecialLinearGroup

noncomputable section

namespace FurtherNotions.Coroot

/-- Two additive families and a multiplicative one in a group with the relations between the
upper and the lower unitriangular matrices and the diagonal ones. -/
structure Relations (F : Type*) [Field F] {Γ : Type*} [Group Γ] (U V : F → Γ) (T : Fˣ → Γ) :
    Prop where
  upper_add : ∀ x y, U (x + y) = U x * U y
  lower_add : ∀ x y, V (x + y) = V x * V y
  diag_mul : ∀ a b, T (a * b) = T a * T b
  diag_upper : ∀ a x, T a * U x = U ((a : F) ^ 2 * x) * T a
  diag_lower : ∀ a x, T a * V x = V ((↑a⁻¹ : F) ^ 2 * x) * T a
  rank_one : ∀ a : Fˣ, U a * V (-(↑a⁻¹ : F)) * U a = T a * (U 1 * V (-1) * U 1)

namespace Relations

variable {F : Type*} [Field F] {Γ : Type*} [Group Γ] {U V : F → Γ} {T : Fˣ → Γ}
  (h : Relations F U V T)

include h

/-- The upper element at zero. -/
theorem upper_zero : U 0 = 1 := by
  have := h.upper_add 0 0
  rwa [add_zero, left_eq_mul] at this

/-- The lower element at zero. -/
theorem lower_zero : V 0 = 1 := by
  have := h.lower_add 0 0
  rwa [add_zero, left_eq_mul] at this

/-- The diagonal element at one. -/
theorem diag_one : T 1 = 1 := by
  have := h.diag_mul 1 1
  rwa [mul_one, left_eq_mul] at this

/-- The inverse of an upper element. -/
theorem upper_neg (x : F) : U (-x) = (U x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h.upper_add, neg_add_cancel, h.upper_zero])

/-- The inverse of a lower element. -/
theorem lower_neg (x : F) : V (-x) = (V x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h.lower_add, neg_add_cancel, h.lower_zero])

/-- The inverse of a diagonal element. -/
theorem diag_inv (a : Fˣ) : T a⁻¹ = (T a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h.diag_mul, inv_mul_cancel, h.diag_one])

omit h in
variable (U V) in
/-- The element of the group for the matrix with rows `(0, 1)` and `(-1, 0)`. -/
def weylElt : Γ := U 1 * V (-1) * U 1

/-- The inverse of the element `weylElt`. -/
theorem weylElt_inv : (weylElt U V)⁻¹ = T (-1) * weylElt U V := by
  have h1 := h.rank_one (-1)
  rw [weylElt, ← h1]
  simp only [Units.val_neg, Units.val_one, inv_neg, inv_one, neg_neg, h.upper_neg, h.lower_neg]
  group

/-- A lower element in terms of upper ones and the element `weylElt`. -/
theorem lower_eq (b : Fˣ) :
    V b = U (↑b⁻¹ : F) * T (-b⁻¹) * weylElt U V * U (↑b⁻¹ : F) := by
  have h1 := h.rank_one (-b⁻¹)
  simp only [Units.val_neg, inv_neg, inv_inv, neg_neg] at h1
  rw [mul_assoc (U _) (T _), weylElt, ← h1, h.upper_neg]
  group

/-- The element `weylElt` inverts the diagonal elements. -/
theorem weylElt_diag (b : Fˣ) : weylElt U V * T b = T b⁻¹ * weylElt U V := by
  have h1 : T b * weylElt U V = T (b ^ 2) * weylElt U V * T b := by
    have h2 := h.rank_one (b ^ 2)
    rw [weylElt, ← h2, mul_assoc, mul_assoc, ← mul_assoc (T b), h.diag_upper, mul_assoc (U _),
      ← mul_assoc (T b) (V _), h.diag_lower, mul_assoc (V _), h.diag_upper]
    simp [mul_assoc, ← inv_pow]
  rw [pow_two, h.diag_mul, mul_assoc, mul_assoc] at h1
  rw [h.diag_inv, eq_inv_mul_iff_mul_eq]
  exact (mul_left_cancel h1).symm

/-- Exchanging an upper and a lower element. -/
theorem swap {p q : F} {d : Fˣ} (hd : (d : F) = 1 + p * q) :
    U p * V q = V (q / d) * T d * U (p / d) := by
  rcases eq_or_ne q 0 with rfl | hq
  · obtain rfl : d = 1 := Units.ext (by simp [hd])
    simp [h.lower_zero, h.diag_one]
  obtain ⟨a, rfl⟩ : IsUnit q := hq.isUnit
  have h1 : U (↑a⁻¹ : F) = U (↑(a * d)⁻¹ : F) * U (p / d) := by
    rw [← h.upper_add]
    congr 1
    simp only [mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
    linear_combination hd
  have h2 : (↑(a * d⁻¹)⁻¹ : F) = p + ↑a⁻¹ := by
    simp only [mul_inv_rev, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
    linear_combination hd
  have h3 : U (↑(a * d⁻¹)⁻¹ : F) * T d = T d * U (↑(a * d)⁻¹ : F) := by
    rw [h.diag_upper]
    congr 2
    simp only [mul_inv_rev, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  have h4 : T (-(a * d⁻¹)⁻¹) * weylElt U V * T d = T (-a⁻¹) * weylElt U V := by
    rw [mul_assoc, h.weylElt_diag, ← mul_assoc, ← h.diag_mul]
    congr 2
    simp [mul_comm]
  calc U p * V a = U (p + ↑a⁻¹) * (T (-a⁻¹) * weylElt U V) * U ↑a⁻¹ := by
        rw [h.lower_eq a, h.upper_add]
        group
    _ = U (p + ↑a⁻¹) * (T (-(a * d⁻¹)⁻¹) * weylElt U V) * (T d * U (↑(a * d)⁻¹ : F)) *
        U (p / d) := by
      rw [← h4, h1]
      group
    _ = V ↑(a * d⁻¹) * T d * U (p / d) := by
      rw [← h3, ← h2, h.lower_eq (a * d⁻¹)]
      group
    _ = _ := by simp [div_eq_mul_inv]

/-- Exchanging a lower and an upper element. -/
theorem swap' {p q : F} {d : Fˣ} (hd : (d : F) = 1 + p * q) :
    V q * U p = U (p / d) * T d⁻¹ * V (q / d) := by
  have h1 := congrArg (·⁻¹) (h.swap (p := -p) (q := -q) (d := d) (by rw [hd, neg_mul_neg]))
  simpa only [mul_inv_rev, h.upper_neg, h.lower_neg, neg_div, inv_inv, ← h.diag_inv,
    ← mul_assoc] using h1

/-- The square of the element `weylElt`. -/
theorem weylElt_mul_self : weylElt U V * weylElt U V = T (-1) := by
  calc weylElt U V * weylElt U V = (T (-1))⁻¹ * (T (-1) * weylElt U V) * weylElt U V := by group
    _ = (T (-1))⁻¹ := by
      rw [← h.weylElt_inv]
      group
    _ = T (-1) := by rw [← h.diag_inv, inv_neg, inv_one]

/-- The element `weylElt` exchanges the upper and the lower elements. -/
theorem weylElt_upper (hF : ∃ s : F, s ≠ 0 ∧ s ≠ 1) (x : F) :
    weylElt U V * U x = V (-x) * weylElt U V := by
  have key : ∀ x : F, x ≠ 0 → x ≠ 1 → weylElt U V * U x = V (-x) * weylElt U V := by
    intro x h0 h1
    obtain ⟨a, ha⟩ : IsUnit (-x) := (neg_ne_zero.2 h0).isUnit
    obtain ⟨b, hb⟩ : IsUnit (1 - x) := (sub_ne_zero.2 h1.symm).isUnit
    have e1 := h.swap' (p := 1 + x) (q := -1) (d := a) (by rw [ha]; ring)
    have e2 := h.swap' (p := 1) (q := -x) (d := b) (by rw [hb]; ring)
    have e3 := h.swap' (p := 1) (q := -x / b + -1) (d := a * b⁻¹) (by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, hb, ha]
      have := sub_ne_zero.2 h1.symm
      field_simp
      ring)
    have f1 : (1 + x) / (a : F) = -1 + 1 / b + (↑b⁻¹ : F) ^ 2 * (1 / ↑(a * b⁻¹)) := by
      have := sub_ne_zero.2 h1.symm
      rw [Units.val_mul, Units.val_inv_eq_inv_val, hb, ha]
      field_simp
      ring
    have f2 : -1 / (a : F) = (-x / b + -1) / ↑(a * b⁻¹) := by
      have := sub_ne_zero.2 h1.symm
      rw [Units.val_mul, Units.val_inv_eq_inv_val, hb, ha]
      field_simp
      ring
    have f3 : a⁻¹ = b⁻¹ * (a * b⁻¹)⁻¹ := by group
    calc weylElt U V * U x = U 1 * (V (-1) * U (1 + x)) := by
          rw [weylElt, h.upper_add]
          group
      _ = U 1 * U ((1 + x) / a) * T a⁻¹ * V (-1 / a) := by
        rw [e1]
        group
      _ = U (1 / b) * (T b⁻¹ * U (1 / ↑(a * b⁻¹))) * T (a * b⁻¹)⁻¹ *
          V ((-x / b + -1) / ↑(a * b⁻¹)) := by
        rw [h.diag_upper, f1, h.upper_add, h.upper_add, h.upper_neg, f2, f3, h.diag_mul b⁻¹]
        group
      _ = U (1 / b) * T b⁻¹ * (V (-x / b + -1) * U 1) := by
        rw [e3]
        group
      _ = V (-x) * U 1 * V (-1) * U 1 := by
        rw [e2, h.lower_add]
        group
      _ = V (-x) * weylElt U V := by
        rw [weylElt]
        group
  rcases eq_or_ne x 0 with rfl | h0
  · rw [neg_zero, h.upper_zero, h.lower_zero, one_mul, mul_one]
  rcases eq_or_ne x 1 with rfl | h1
  · obtain ⟨s, hs0, hs1⟩ := hF
    calc weylElt U V * U 1 = weylElt U V * U s * U (1 - s) := by
          rw [mul_assoc, ← h.upper_add, add_sub_cancel]
      _ = V (-s) * (weylElt U V * U (1 - s)) := by rw [key s hs0 hs1, mul_assoc]
      _ = V (-s) * V (-(1 - s)) * weylElt U V := by
        rw [key _ (sub_ne_zero.2 hs1.symm) (by simpa using hs0), mul_assoc]
      _ = V (-1) * weylElt U V := by
        rw [← h.lower_add]
        congr 2
        ring
  · exact key x h0 h1

/-- The element `weylElt` exchanges the lower and the upper elements. -/
theorem weylElt_lower (hF : ∃ s : F, s ≠ 0 ∧ s ≠ 1) (x : F) :
    weylElt U V * V x = U (-x) * weylElt U V := by
  have h1 := h.diag_upper (-1) (-x)
  have h2 := h.weylElt_upper hF (-x)
  rw [Units.val_neg, Units.val_one, neg_one_sq, one_mul] at h1
  rw [neg_neg] at h2
  refine mul_right_cancel (b := weylElt U V) ?_
  rw [mul_assoc, ← h2, ← mul_assoc, h.weylElt_mul_self, h1, mul_assoc, h.weylElt_mul_self]

/-- An upper element followed by the element `weylElt`. -/
theorem upper_mul_weylElt (a : Fˣ) :
    U a * weylElt U V = V (↑a⁻¹ : F) * T (-a) * U (-(↑a⁻¹ : F)) := by
  have h1 := h.swap (p := a + 1) (q := -1) (d := -a) (by rw [Units.val_neg]; ring)
  have h2 : -(↑a⁻¹ : F) = (a + 1) / ↑(-a) + 1 := by
    rw [Units.val_neg, Units.val_inv_eq_inv_val]
    field_simp
    ring
  have h3 : (↑a⁻¹ : F) = -1 / ↑(-a) := by
    rw [Units.val_neg, Units.val_inv_eq_inv_val, neg_div_neg_eq, one_div]
  calc U a * weylElt U V = U (a + 1) * V (-1) * U 1 := by
        rw [weylElt, h.upper_add]
        group
    _ = _ := by rw [h1, h2, h.upper_add ((a + 1) / ↑(-a)), ← h3, mul_assoc _ (U _)]

omit h in
variable (U V T) in
open Classical in
/-- The value at a matrix of the homomorphism out of `SL(2, F)`. -/
def value (M : SL(2, F)) : Γ :=
  if h : M 0 0 = 0 then
    if h' : M 0 1 = 0 then 1 else V (M 1 1 / M 0 1) * T (Units.mk0 _ h') * weylElt U V
  else V (M 1 0 / M 0 0) * T (Units.mk0 _ h) * U (M 0 1 / M 0 0)

omit h in
/-- The value at a matrix whose first entry is a unit. -/
theorem value_of_fst {M : SL(2, F)} {a : Fˣ} (ha : M 0 0 = a) :
    value U V T M = V (M 1 0 / a) * T a * U (M 0 1 / a) := by
  have h0 : M 0 0 ≠ 0 := ha ▸ a.ne_zero
  have h1 : Units.mk0 (M 0 0) h0 = a := Units.ext ha
  rw [value, dif_neg h0, h1, ha]

/-- The value at a matrix whose second entry is a unit. -/
theorem value_of_snd {M : SL(2, F)} {b : Fˣ} (hb : M 0 1 = b) :
    value U V T M = V (M 1 1 / b) * T b * U (-(M 0 0) / b) * weylElt U V := by
  rcases eq_or_ne (M 0 0) 0 with h0 | h0
  · have h1 : M 0 1 ≠ 0 := hb ▸ b.ne_zero
    have h2 : Units.mk0 (M 0 1) h1 = b := Units.ext hb
    rw [value, dif_pos h0, dif_neg h1, h2, h0, neg_zero, zero_div, h.upper_zero, mul_one, hb]
  · obtain ⟨a, ha⟩ := h0.isUnit
    have hdet : a * M 1 1 - b * M 1 0 = 1 := by
      rw [ha, ← hb, ← Matrix.det_fin_two, M.det_coe]
    have h1 : -(M 0 0) / (b : F) = ↑(-(a * b⁻¹)) := by
      rw [Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val, ha, neg_div, div_eq_mul_inv]
    have h2 : (↑(-(a * b⁻¹))⁻¹ : F) = -(b / a) := by
      simp [inv_neg, div_eq_mul_inv]
    have h3 : M 1 0 / (a : F) = M 1 1 / b + (b : F)⁻¹ ^ 2 * -(b / a) := by
      field_simp
      linear_combination -hdet
    have h4 := h.diag_lower b (-(b / a))
    have h5 := h.diag_mul b (a * b⁻¹)
    rw [Units.val_inv_eq_inv_val] at h4
    rw [mul_comm a, mul_inv_cancel_left] at h5
    rw [value_of_fst ha.symm, mul_assoc _ (U _), h1, h.upper_mul_weylElt, neg_neg, h2, neg_neg, hb,
      h3, h.lower_add, h5, mul_comm a]
    simp only [← mul_assoc]
    rw [mul_assoc _ (T b) (V _), h4]
    simp only [← mul_assoc]

omit h in
/-- The determinant of a matrix in `SL(2, F)` by its entries. -/
theorem entries_det (M : SL(2, F)) : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
  rw [← Matrix.det_fin_two, M.det_coe]

/-- The value at the product of a matrix with an upper unitriangular one. -/
theorem value_mul_upper (hF : ∃ s : F, s ≠ 0 ∧ s ≠ 1) (M : SL(2, F)) (x : F) :
    value U V T (M * transvection (zero_ne_one (α := Fin 2)) x) = value U V T M * U x := by
  set N := M * transvection (zero_ne_one (α := Fin 2)) x with hN
  have h00 : N 0 0 = M 0 0 := by simp [hN, Matrix.mul_apply, transvection_coe]
  have h01 : N 0 1 = M 0 0 * x + M 0 1 := by simp [hN, Matrix.mul_apply, transvection_coe]
  have h10 : N 1 0 = M 1 0 := by simp [hN, Matrix.mul_apply, transvection_coe]
  have h11 : N 1 1 = M 1 0 * x + M 1 1 := by simp [hN, Matrix.mul_apply, transvection_coe]
  have hdet := entries_det M
  rcases eq_or_ne (M 0 0) 0 with h0 | h0
  · rw [h0, zero_mul, zero_sub] at hdet
    obtain ⟨b, hb⟩ : IsUnit (M 0 1) := isUnit_iff_ne_zero.2 fun h1 => by simp [h1] at hdet
    have h1 := h.diag_lower b (-x)
    have h2 : N 1 1 / b = M 1 1 / b + (↑b⁻¹ : F) ^ 2 * -x := by
      rw [← hb] at hdet
      rw [h11, Units.val_inv_eq_inv_val]
      field_simp
      linear_combination -x * hdet
    rw [h.value_of_snd hb.symm, h.value_of_snd (b := b) (by rw [h01, h0, hb]; ring), h00, h0,
      neg_zero, zero_div, h.upper_zero, mul_one, mul_one, mul_assoc _ (weylElt U V),
      h.weylElt_upper hF, h2, h.lower_add]
    simp only [← mul_assoc]
    rw [mul_assoc _ (T b) (V _), h1]
    simp only [← mul_assoc]
  · obtain ⟨a, ha⟩ := h0.isUnit
    rw [value_of_fst ha.symm, value_of_fst (h00.trans ha.symm), mul_assoc _ (U _), ← h.upper_add,
      h10, h01, ← ha, add_comm, add_div, mul_div_cancel_left₀ _ a.ne_zero]

/-- The value at the product of a matrix with a lower unitriangular one. -/
theorem value_mul_lower (hF : ∃ s : F, s ≠ 0 ∧ s ≠ 1) (M : SL(2, F)) (x : F) :
    value U V T (M * transvection (one_ne_zero (α := Fin 2)) x) = value U V T M * V x := by
  set N := M * transvection (one_ne_zero (α := Fin 2)) x with hN
  have h00 : N 0 0 = M 0 0 + M 0 1 * x := by simp [hN, Matrix.mul_apply, transvection_coe]
  have h01 : N 0 1 = M 0 1 := by simp [hN, Matrix.mul_apply, transvection_coe]
  have h10 : N 1 0 = M 1 0 + M 1 1 * x := by simp [hN, Matrix.mul_apply, transvection_coe]
  have h11 : N 1 1 = M 1 1 := by simp [hN, Matrix.mul_apply, transvection_coe]
  have hdet := entries_det M
  rcases eq_or_ne (M 0 1) 0 with h0 | h0
  · rw [h0, zero_mul, sub_zero] at hdet
    obtain ⟨a, ha⟩ : IsUnit (M 0 0) := isUnit_iff_ne_zero.2 fun h1 => by simp [h1] at hdet
    have h1 := h.diag_lower a x
    have h2 : N 1 0 / a = M 1 0 / a + (↑a⁻¹ : F) ^ 2 * x := by
      rw [← ha] at hdet
      rw [h10, Units.val_inv_eq_inv_val]
      field_simp
      linear_combination x * hdet
    rw [value_of_fst ha.symm, value_of_fst (a := a) (by rw [h00, h0, ha]; ring), h01, h0,
      zero_div, h.upper_zero, mul_one, mul_one, h2, h.lower_add, mul_assoc _ (T a) (V x), h1]
    simp only [← mul_assoc]
  · obtain ⟨b, hb⟩ := h0.isUnit
    have h1 : -(M 0 0 + M 0 1 * x) / (b : F) = -(M 0 0) / b + -x := by
      rw [← hb]
      field_simp
      ring
    rw [h.value_of_snd hb.symm, h.value_of_snd (h01.trans hb.symm), h11, h00, h1, h.upper_add,
      mul_assoc _ (weylElt U V) (V x), h.weylElt_lower hF]
    simp only [← mul_assoc]

/-- The value at the identity matrix. -/
theorem value_one : value U V T 1 = 1 := by
  rw [value_of_fst (a := 1) rfl]
  simp [h.diag_one, h.upper_zero, h.lower_zero]

/-- **The values are multiplicative.** -/
theorem value_mul (hF : ∃ s : F, s ≠ 0 ∧ s ≠ 1) (M N : SL(2, F)) :
    value U V T (M * N) = value U V T M * value U V T N := by
  let u : F → SL(2, F) := transvection (zero_ne_one (α := Fin 2))
  let l : F → SL(2, F) := transvection (one_ne_zero (α := Fin 2))
  have hu : ∀ x M, value U V T (M * u x) = value U V T M * value U V T (u x) := fun x M => by
    rw [h.value_mul_upper hF, ← one_mul (u x), h.value_mul_upper hF, h.value_one, one_mul]
  have hl : ∀ x M, value U V T (M * l x) = value U V T M * value U V T (l x) := fun x M => by
    rw [h.value_mul_lower hF, ← one_mul (l x), h.value_mul_lower hF, h.value_one, one_mul]
  have hmul : ∀ N N' : SL(2, F), (∀ M, value U V T (M * N) = value U V T M * value U V T N) →
      (∀ M, value U V T (M * N') = value U V T M * value U V T N') →
      ∀ M, value U V T (M * (N * N')) = value U V T M * value U V T (N * N') :=
    fun N N' h1 h2 M => by rw [← mul_assoc, h2, h1, h2 N, mul_assoc]
  have key : ∀ N : SL(2, F), N 1 0 ≠ 0 →
      ∀ M, value U V T (M * N) = value U V T M * value U V T N := fun N h0 => by
    have hN : N = u ((N 0 0 - 1) / N 1 0) * l (N 1 0) * u ((N 1 1 - 1) / N 1 0) := by
      have hdet := entries_det N
      ext i j
      fin_cases i <;> fin_cases j <;> simp [u, l, Matrix.mul_apply, transvection_coe]
      · field_simp
        ring
      · field_simp
        linear_combination -hdet
      · field_simp
        ring
    rw [hN]
    exact hmul _ _ (hmul _ _ (hu _) (hl _)) (hu _)
  rcases eq_or_ne (N 1 0) 0 with h0 | h0
  · have hdet := entries_det N
    have h1 : (N * l 1) 1 0 ≠ 0 := fun h1 => by
      simp only [l, transvection_coe, coe_mul, Matrix.mul_apply] at h1
      simp [h0] at h1
      simp [h0, h1] at hdet
    refine mul_right_cancel (b := V 1) ?_
    rw [← h.value_mul_lower hF, mul_assoc M N, key _ h1, h.value_mul_lower hF, mul_assoc]
  · exact key N h0 M

end Relations

end FurtherNotions.Coroot
