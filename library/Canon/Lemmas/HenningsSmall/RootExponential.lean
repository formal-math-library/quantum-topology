import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Exponentials and quantum numbers with exponents modulo `ℓ`

For a primitive `ℓ`-th root of unity `q` the power `q ^ x` depends on `x : ZMod ℓ` only. We record
the rules for this exponential, the orthogonality relation and the quantum numbers
`[x] = (q ^ x - q ^ (-x)) / (q - q⁻¹)`; for odd `ℓ` these vanish only at `x = 0`.
-/

noncomputable section

namespace HenningsSmall

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} [NeZero ℓ]

variable (q) in
/-- The power `q ^ x` for an exponent `x` modulo `ℓ`. -/
def rootExp (x : ZMod ℓ) : k := (q : k) ^ x.val

variable (q) in
/-- The quantum number `[x] = (q ^ x - q ^ (-x)) / (q - q⁻¹)` for `x` modulo `ℓ`. -/
def quantumNumber (x : ZMod ℓ) : k :=
  (rootExp q x - rootExp q (-x)) / ((q : k) - (q : k)⁻¹)

omit [NeZero ℓ] in
/-- `q ^ x` at a natural exponent. -/
theorem rootExp_natCast (hq : (q : k) ^ ℓ = 1) (n : ℕ) :
    rootExp q (n : ZMod ℓ) = (q : k) ^ n := by
  rw [rootExp, ZMod.val_natCast]
  exact (pow_eq_pow_mod n hq).symm

omit [NeZero ℓ] in
/-- `q ^ 0 = 1`. -/
@[simp] theorem rootExp_zero : rootExp q (0 : ZMod ℓ) = 1 := by simp [rootExp]

omit [NeZero ℓ] in
/-- `q ^ 1 = q`. -/
theorem rootExp_one (hq : (q : k) ^ ℓ = 1) : rootExp q (1 : ZMod ℓ) = (q : k) := by
  simpa using rootExp_natCast (ℓ := ℓ) hq 1

/-- `q ^ (x + y) = q ^ x q ^ y`. -/
theorem rootExp_add (hq : (q : k) ^ ℓ = 1) (x y : ZMod ℓ) :
    rootExp q (x + y) = rootExp q x * rootExp q y :=
  (AddChar.zmodChar ℓ hq).map_add_eq_mul x y

omit [NeZero ℓ] in
/-- `q ^ x` is invertible. -/
theorem rootExp_ne_zero (x : ZMod ℓ) : rootExp q x ≠ 0 := pow_ne_zero _ q.ne_zero

/-- `q ^ (-x) = (q ^ x)⁻¹`. -/
theorem rootExp_neg (hq : (q : k) ^ ℓ = 1) (x : ZMod ℓ) :
    rootExp q (-x) = (rootExp q x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← rootExp_add hq, neg_add_cancel, rootExp_zero])

/-- `q ^ (x - y) = q ^ x (q ^ y)⁻¹`. -/
theorem rootExp_sub (hq : (q : k) ^ ℓ = 1) (x y : ZMod ℓ) :
    rootExp q (x - y) = rootExp q x * (rootExp q y)⁻¹ := by
  rw [sub_eq_add_neg, rootExp_add hq, rootExp_neg hq]

/-- `q ^ x = 1` only for `x = 0`. -/
theorem rootExp_eq_one_iff (hζ : IsPrimitiveRoot (q : k) ℓ) {x : ZMod ℓ} :
    rootExp q x = 1 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, rootExp_zero]⟩
  exact (ZMod.val_eq_zero x).1
    (Nat.eq_zero_of_dvd_of_lt ((hζ.pow_eq_one_iff_dvd _).1 h) (ZMod.val_lt x))

/-- Orthogonality of the exponentials. -/
theorem sum_rootExp_mul (hζ : IsPrimitiveRoot (q : k) ℓ) (b : ZMod ℓ) :
    ∑ x : ZMod ℓ, rootExp q (x * b) = if b = 0 then (ℓ : k) else 0 := by
  split_ifs with h
  · simp [h]
  · have hψ : (AddChar.zmodChar ℓ hζ.pow_eq_one).mulShift b ≠ 1 :=
      AddChar.zmodChar_primitive_of_primitive_root ℓ hζ h
    rw [← AddChar.sum_eq_zero_of_ne_one hψ]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [AddChar.mulShift_apply, mul_comm, rootExp, AddChar.zmodChar_apply]

/-- `(ℓ : k) ≠ 0` for a primitive `ℓ`-th root of unity. -/
theorem natCast_order_ne_zero (hζ : IsPrimitiveRoot (q : k) ℓ) : (ℓ : k) ≠ 0 :=
  hζ.neZero'.out

omit [NeZero ℓ] in
/-- `2` is invertible modulo an odd number. -/
theorem isUnit_two (hodd : Odd ℓ) : IsUnit (2 : ZMod ℓ) := by
  exact_mod_cast (ZMod.isUnit_iff_coprime 2 ℓ).2 (Nat.coprime_two_left.2 hodd)

omit [NeZero ℓ] in
/-- For odd `ℓ`, `x + x = 0` only for `x = 0`. -/
theorem add_self_eq_zero_iff (hodd : Odd ℓ) {x : ZMod ℓ} : x + x = 0 ↔ x = 0 := by
  rw [← two_mul, (isUnit_two hodd).mul_right_eq_zero]

omit [NeZero ℓ] in
/-- `q - q⁻¹ ≠ 0`. -/
theorem rootExp_sub_inv_ne_zero (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ) :
    (q : k) - (q : k)⁻¹ ≠ 0 := by
  intro h
  have h2 : (q : k) ^ 2 = 1 := by
    have h' : (q : k) * (q : k) = (q : k) * (q : k)⁻¹ := by rw [← sub_eq_zero.1 h]
    rw [sq, h', mul_inv_cancel₀ q.ne_zero]
  exact hζ.pow_ne_one_of_pos_of_lt two_ne_zero (by omega) h2

omit [NeZero ℓ] in
/-- `[0] = 0`. -/
@[simp] theorem quantumNumber_zero : quantumNumber q (0 : ZMod ℓ) = 0 := by
  simp [quantumNumber]

/-- `[1] = 1`. -/
theorem quantumNumber_one (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ) :
    quantumNumber q (1 : ZMod ℓ) = 1 := by
  rw [quantumNumber, rootExp_neg hζ.pow_eq_one, rootExp_one hζ.pow_eq_one,
    div_self (rootExp_sub_inv_ne_zero hζ hℓ)]

omit [NeZero ℓ] in
/-- `[-x] = -[x]`. -/
theorem quantumNumber_neg (x : ZMod ℓ) : quantumNumber q (-x) = -quantumNumber q x := by
  rw [quantumNumber, quantumNumber, neg_neg, ← neg_div, neg_sub]

/-- For odd `ℓ`, `[x] ≠ 0` when `x ≠ 0`. -/
theorem quantumNumber_ne_zero (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ)
    {x : ZMod ℓ} (hx : x ≠ 0) : quantumNumber q x ≠ 0 := by
  refine div_ne_zero (fun h => hx ((add_self_eq_zero_iff hodd).1
    ((rootExp_eq_one_iff hζ).1 ?_))) (rootExp_sub_inv_ne_zero hζ hℓ)
  conv_lhs => rw [rootExp_add hζ.pow_eq_one]
  nth_rw 2 [sub_eq_zero.1 h]
  rw [← rootExp_add hζ.pow_eq_one, add_neg_cancel, rootExp_zero]

end HenningsSmall
