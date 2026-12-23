/-
The homomorphism from the units of `ℂ` to the extended pre-Bloch group.
-/
import Canon.Lemmas.FurtherTheory.FlattenedBloch.Relation

/-!
# The homomorphism `χ` and the classes `[z; p, q]`

One step of the second integer changes the class of a flattening of the shape `z` by an element
`χ z` that does not depend on the integers and is multiplicative in `z`. One step of the first
integer changes it by `χ (1 - z)`. So the class of `[z; p, q]` is `[z; 0, 0]` plus
`p χ (1 - z) + q χ z`.

All comes from differences of lifted five-term relations over the same shapes.

## Main definitions and results

* `FurtherTheory.FlattenedBlochGroup.chi`: the homomorphism `χ`.
* `FurtherTheory.FlattenedBlochGroup.symbol_eq_add_chi`: the class of `(z; p, q)`.
* `FurtherTheory.FlattenedBlochGroup.symbol_eq_corners`: the same class in the four classes with
  integers `0` and `1`.
-/

noncomputable section

namespace FurtherTheory.FlattenedBlochGroup

open FlattenedBloch Additive

/-- The change of the class of `(z; 0, q)` when the second integer is raised by one. -/
def secondStep (z : PreBloch.Shape) (q : ℤ) : PreBlochGroup :=
  PreBlochGroup.symbol ⟨z, 0, q + 1⟩ - PreBlochGroup.symbol ⟨z, 0, q⟩

/-- The change of the class of `(z; p, 0)` when the first integer is raised by one. -/
def firstStep (z : PreBloch.Shape) (p : ℤ) : PreBlochGroup :=
  PreBlochGroup.symbol ⟨z, p + 1, 0⟩ - PreBlochGroup.symbol ⟨z, p, 0⟩

/-- By the transfer relation a step of the second integer does not depend on the first. -/
theorem secondStep_eq (z : PreBloch.Shape) (p q : ℤ) :
    PreBlochGroup.symbol ⟨z, p, q + 1⟩ - PreBlochGroup.symbol ⟨z, p, q⟩ = secondStep z q := by
  rw [secondStep, sub_eq_sub_iff_add_eq_add, transfer z p (q + 1) 0 q, add_comm]

/-- By the transfer relation a step of the first integer does not depend on the second. -/
theorem firstStep_eq (z : PreBloch.Shape) (p q : ℤ) :
    PreBlochGroup.symbol ⟨z, p + 1, q⟩ - PreBlochGroup.symbol ⟨z, p, q⟩ = firstStep z p := by
  rw [firstStep, sub_eq_sub_iff_add_eq_add, transfer z (p + 1) q p 0]

/-- Steps of the second integers of the first three flattenings of a configuration cancel, at any
integers. -/
theorem secondStep_relation {x y u : PreBloch.Shape} (hxy : x ≠ y) (hu : u.1 = y.1 / x.1)
    (c d e : ℤ) : secondStep x c - secondStep y d + secondStep u e = 0 := by
  obtain ⟨u', v, w, k, hu', -, -, h⟩ := exists_configuration x y hxy
  obtain rfl : u = u' := Subtype.ext (hu.trans hu'.symm)
  have h₀ := fiveTerm_eq_zero (h 0 0 c d e)
  have h₁ := fiveTerm_eq_zero (h 0 0 (c + 1) (d + 1) (e + 1))
  simp only [Matrix.cons_val, add_sub_add_right_eq_sub, sub_zero, zero_add] at h₀ h₁
  rw [← secondStep_eq u (k 0) e, secondStep, secondStep]
  linear_combination (norm := abel) h₁ - h₀

/-- A simultaneous step of the first two first integers of a configuration is undone by a step of
the last second integer. -/
theorem firstStep_relation {x y w : PreBloch.Shape} (hxy : x ≠ y)
    (hw : w.1 = (1 - x.1) / (1 - y.1)) (a b : ℤ) :
    ∃ e, firstStep x a - firstStep y b - secondStep w e = 0 := by
  obtain ⟨u, v, w', k, -, -, hw', h⟩ := exists_configuration x y hxy
  obtain rfl : w = w' := Subtype.ext (hw.trans hw'.symm)
  have h₀ := fiveTerm_eq_zero (h a b 0 0 0)
  have h₁ := fiveTerm_eq_zero (h (a + 1) (b + 1) 0 0 0)
  simp only [Matrix.cons_val, add_sub_add_right_eq_sub, sub_zero, zero_add] at h₀ h₁
  refine ⟨0 - (a + 1) + k 4, ?_⟩
  rw [← secondStep_eq w (k 3), firstStep, firstStep,
    show 0 - (a + 1) + k 4 + 1 = 0 - a + k 4 by ring]
  linear_combination (norm := abel) h₁ - h₀

/-- A step of the first integer of the second flattening of a configuration alone. -/
theorem firstStep_cancel {x y u v : PreBloch.Shape} (hxy : x ≠ y) (hu : u.1 = y.1 / x.1)
    (hv : v.1 = (1 - x.1⁻¹) / (1 - y.1⁻¹)) :
    ∃ b c, -firstStep y 0 + firstStep u b - firstStep v c = 0 := by
  obtain ⟨u', v', w, k, hu', hv', -, h⟩ := exists_configuration x y hxy
  obtain rfl : u = u' := Subtype.ext (hu.trans hu'.symm)
  obtain rfl : v = v' := Subtype.ext (hv.trans hv'.symm)
  have h₀ := fiveTerm_eq_zero (h 0 0 0 0 0)
  have h₁ := fiveTerm_eq_zero (h 0 1 0 0 0)
  simp only [Matrix.cons_val, sub_zero, zero_add, add_zero] at h₀ h₁
  refine ⟨k 0, k 1, ?_⟩
  rw [← firstStep_eq v (k 1) (k 2), firstStep, firstStep, add_comm (k 0), add_comm (k 1), zero_add]
  linear_combination (norm := abel) h₁ - h₀

/-- Two shapes have a third one different from both. -/
theorem exists_shape_ne (x y : PreBloch.Shape) : ∃ z : PreBloch.Shape, z ≠ x ∧ z ≠ y := by
  obtain ⟨z, hz⟩ := (Set.toFinite ({0, 1, x.1, y.1} : Set ℂ)).exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
  exact ⟨⟨z, hz.1, hz.2.1⟩, fun h => hz.2.2.1 (congrArg Subtype.val h),
    fun h => hz.2.2.2 (congrArg Subtype.val h)⟩

/-- The quotient of two different shapes is a shape. -/
theorem exists_shape_div {x y : PreBloch.Shape} (hxy : x ≠ y) :
    ∃ u : PreBloch.Shape, u.1 = y.1 / x.1 :=
  ⟨⟨y.1 / x.1, div_ne_zero y.2.1 x.2.1, fun e =>
    hxy (Subtype.ext ((div_eq_one_iff_eq x.2.1).1 e).symm)⟩, rfl⟩

/-- A step of the second integer does not depend on the integer. -/
theorem secondStep_const (z : PreBloch.Shape) (q : ℤ) : secondStep z q = secondStep z 0 := by
  obtain ⟨y, hy, -⟩ := exists_shape_ne z z
  obtain ⟨u, hu⟩ := exists_shape_div hy.symm
  have h₀ := secondStep_relation hy.symm hu 0 0 0
  rw [← secondStep_relation hy.symm hu q 0 0, sub_add, sub_add, sub_left_inj] at h₀
  exact h₀.symm

/-- The step of the second integer is multiplicative in the shape. -/
theorem secondStep_mul {x y u : PreBloch.Shape} (h : u.1 = x.1 * y.1) :
    secondStep u 0 = secondStep x 0 + secondStep y 0 := by
  have hxu : x ≠ u := fun e => y.2.2 (mul_left_cancel₀ x.2.1 (by rw [← h, ← e, mul_one]))
  have := secondStep_relation hxu (u := y) (by rw [h, mul_div_cancel_left₀ _ x.2.1]) 0 0 0
  rw [sub_add_eq_add_sub, sub_eq_zero] at this
  exact this.symm

/-- The step of the second integer at an inverse shape. -/
theorem secondStep_inv {x y : PreBloch.Shape} (h : x.1 * y.1 = 1) :
    secondStep x 0 + secondStep y 0 = 0 := by
  obtain ⟨c, hcx, -⟩ := exists_shape_ne x x
  obtain ⟨u, hu⟩ := exists_shape_div hcx.symm
  have hx : c.1 = x.1 * u.1 := by rw [hu, mul_div_cancel₀ _ x.2.1]
  have hy : u.1 = c.1 * y.1 := by
    rw [hu, div_eq_iff x.2.1, mul_assoc, mul_comm y.1, h, mul_one]
  have e₁ := secondStep_mul hx
  rw [secondStep_mul hy, add_left_comm, left_eq_add] at e₁
  exact e₁

open scoped Classical in
/-- The homomorphism `χ` from the units of `ℂ`, whose value at `z ≠ 1` is
`[z; 0, 1] - [z; 0, 0]`. -/
def chi : Additive ℂˣ →+ PreBlochGroup :=
  AddMonoidHom.mk' (fun t => if h : (t.toMul : ℂ) = 1 then 0 else
    secondStep ⟨t.toMul, t.toMul.ne_zero, h⟩ 0) fun s t => by
    by_cases hs : (s.toMul : ℂ) = 1
    · simp [hs]
    by_cases ht : (t.toMul : ℂ) = 1
    · simp [ht]
    by_cases hst : (s.toMul : ℂ) * t.toMul = 1
    · simp only [toMul_add, Units.val_mul, hst, hs, ht, dif_pos, dif_neg, not_false_iff]
      exact (secondStep_inv hst).symm
    · simp only [toMul_add, Units.val_mul, hst, hs, ht, dif_neg, not_false_iff]
      exact secondStep_mul rfl

/-- The value of `χ` at a shape is one step of the second integer. -/
theorem chi_units_fst (z : PreBloch.Shape) (p q : ℤ) : chi z.units.1 =
    PreBlochGroup.symbol ⟨z, p, q + 1⟩ - PreBlochGroup.symbol ⟨z, p, q⟩ := by
  rw [secondStep_eq, secondStep_const]
  exact dif_neg z.2.2

/-- The quotient of the complements of two different shapes is a shape. -/
theorem exists_shape_div_one_sub {x y : PreBloch.Shape} (hxy : x ≠ y) :
    ∃ w : PreBloch.Shape, w.1 = (1 - x.1) / (1 - y.1) :=
  have hx : (1 : ℂ) - x.1 ≠ 0 := sub_ne_zero.2 x.2.2.symm
  have hy : (1 : ℂ) - y.1 ≠ 0 := sub_ne_zero.2 y.2.2.symm
  ⟨⟨_, div_ne_zero hx hy, fun e => hxy (Subtype.ext (by simpa using (div_eq_one_iff_eq hy).1 e))⟩,
    rfl⟩

/-- The steps of the first integers at two shapes differ by the values of `χ` at the complements
of the shapes. -/
theorem firstStep_sub_chi (x y : PreBloch.Shape) (a b : ℤ) :
    firstStep x a - chi x.units.2 = firstStep y b - chi y.units.2 := by
  have key : ∀ {x y : PreBloch.Shape} (_ : x ≠ y) (a b : ℤ),
      firstStep x a - chi x.units.2 = firstStep y b - chi y.units.2 := by
    intro x y hxy a b
    obtain ⟨w, hw⟩ := exists_shape_div_one_sub hxy
    obtain ⟨e, he⟩ := firstStep_relation hxy hw a b
    have h : x.units.2 = w.units.1 + y.units.2 := by
      refine Additive.toMul.injective (Units.ext ?_)
      show 1 - x.1 = w.1 * (1 - y.1)
      rw [hw, div_mul_cancel₀ _ (sub_ne_zero.2 y.2.2.symm)]
    rw [h, map_add, chi_units_fst w 0 e]
    rw [← secondStep_eq w 0 e] at he
    linear_combination (norm := abel) he
  obtain ⟨z, hzx, hzy⟩ := exists_shape_ne x y
  exact (key hzx.symm a 0).trans (key hzy 0 b)

/-- A step of the first integer is the value of `χ` at the complement of the shape. -/
theorem firstStep_eq_chi (z : PreBloch.Shape) (p : ℤ) : firstStep z p = chi z.units.2 := by
  obtain ⟨x, hx, -⟩ := exists_shape_ne z z
  obtain ⟨u, hu⟩ := exists_shape_div hx
  have hi : ∀ t : PreBloch.Shape, (1 : ℂ) - t.1⁻¹ ≠ 0 := fun t =>
    sub_ne_zero.2 fun e => t.2.2 (inv_eq_one.1 e.symm)
  let v : PreBloch.Shape := ⟨(1 - x.1⁻¹) / (1 - z.1⁻¹), div_ne_zero (hi x) (hi z), fun e =>
    hx (Subtype.ext (by simpa using (div_eq_one_iff_eq (hi z)).1 e))⟩
  obtain ⟨b, c, h⟩ := firstStep_cancel hx hu (v := v) rfl
  have hunits : u.units.2 = z.units.2 + v.units.2 := by
    refine Additive.toMul.injective (Units.ext ?_)
    show 1 - u.1 = (1 - z.1) * (1 - (1 - x.1⁻¹) / (1 - z.1⁻¹))
    have := x.2.1
    have := z.2.1
    have := hi z
    have hz : z.1 - 1 ≠ 0 := sub_ne_zero.2 z.2.2
    rw [hu]
    field_simp
    ring
  have h₁ := firstStep_sub_chi u z b p
  have h₂ := firstStep_sub_chi v z c p
  have h₃ := firstStep_sub_chi z z 0 p
  rw [hunits, map_add] at h₁
  rw [← sub_eq_zero]
  linear_combination (norm := abel) h₁ - h₂ - h₃ - h

/-- The class of `(z; p, q)` is `[z; 0, 0] + p χ (1 - z) + q χ z`. -/
theorem symbol_eq_add_chi (z : PreBloch.Shape) (p q : ℤ) : PreBlochGroup.symbol ⟨z, p, q⟩ =
    PreBlochGroup.symbol ⟨z, 0, 0⟩ + p • chi z.units.2 + q • chi z.units.1 := by
  have hp : PreBlochGroup.symbol ⟨z, p, 0⟩ =
      PreBlochGroup.symbol ⟨z, 0, 0⟩ + p • chi z.units.2 := by
    induction p with
    | zero => simp
    | succ n ih =>
      have h := firstStep_eq_chi z n
      rw [firstStep, sub_eq_iff_eq_add, ih] at h
      rw [h, add_smul, one_smul]
      abel
    | pred n ih =>
      have h := firstStep_eq_chi z (-n - 1)
      rw [firstStep, sub_add_cancel, ih] at h
      rw [sub_smul, one_smul]
      linear_combination (norm := abel) -h
  induction q with
  | zero => simp [hp]
  | succ n ih =>
    have h := chi_units_fst z p n
    rw [ih] at h
    rw [add_smul, one_smul]
    linear_combination (norm := abel) -h
  | pred n ih =>
    have h := chi_units_fst z p (-n - 1)
    rw [sub_add_cancel, ih] at h
    rw [sub_smul, one_smul]
    linear_combination (norm := abel) h

/-- The class of a flattening in the four classes of the same shape with integers `0` and `1`. -/
theorem symbol_eq_corners (z : PreBloch.Shape) (p q : ℤ) : PreBlochGroup.symbol ⟨z, p, q⟩ =
    (p * q) • PreBlochGroup.symbol ⟨z, 1, 1⟩ - (p * q - p) • PreBlochGroup.symbol ⟨z, 1, 0⟩ -
      (p * q - q) • PreBlochGroup.symbol ⟨z, 0, 1⟩ +
      (p * q - p - q + 1) • PreBlochGroup.symbol ⟨z, 0, 0⟩ := by
  rw [symbol_eq_add_chi z p q, symbol_eq_add_chi z 1 1, symbol_eq_add_chi z 1 0,
    symbol_eq_add_chi z 0 1]
  module

end FurtherTheory.FlattenedBlochGroup

end
