/-
Taylor coefficients in a filtered field.
-/
import Canon.Lemmas.Homfly.FangZong.VertexSpecialisation
import Canon.RingTheory.LaurentSeries.Derivation
import Mathlib.Algebra.GradedMonoid

/-!
# Taylor coefficients in a filtered field

Let the field `E` have a filtration by subgroups.  The power series over `E` with the constant
coefficient in one step and the others in the step before have products of the same kind, so they
filter the Laurent series over `E`.  Here are the weights `β - 1 - a` of a torus that move with the
variable `β`: if the numbers `(a + s)⁻¹` lie in step `-1`, the inverse of the weight does as well.

## Main definitions

* `GromovWitten.AnyLift.taylorLE`: these power series, with the condition up to one power.

## Main results

* `GromovWitten.AnyLift.gradedMul_taylorLE`: products.
* `GromovWitten.AnyLift.mem_taylorLE_succ`: one coefficient more, from the derivative.
* `GromovWitten.AnyLift.inv_weight_add`: the inverse of a weight.
-/

noncomputable section

open Finset HahnSeries Homfly

namespace GromovWitten.AnyLift

variable {E : Type*} [Field E] (H : ℤ → AddSubgroup E)

/-- The power series with the constant coefficient in step `m` and those of the variable up to its
power `k` in step `m - 1`. -/
def taylorLE (k : ℕ) (m : ℤ) : AddSubgroup (LaurentSeries E) where
  carrier := {y | (∀ j < 0, y.coeff j = 0) ∧ ∀ j : ℕ, j ≤ k →
    y.coeff j ∈ H (if j = 0 then m else m - 1)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => zero_mem _⟩
  add_mem' hf hg := ⟨fun j hj => by rw [HahnSeries.coeff_add, hf.1 j hj, hg.1 j hj, add_zero],
    fun j hj => add_mem (hf.2 j hj) (hg.2 j hj)⟩
  neg_mem' hf := ⟨fun j hj => by rw [HahnSeries.coeff_neg, hf.1 j hj, neg_zero],
    fun j hj => neg_mem (hf.2 j hj)⟩

variable {H} {k : ℕ} {m n : ℤ} {y z : LaurentSeries E}

/-- The condition on the coefficients. -/
theorem mem_taylorLE : y ∈ taylorLE H k m ↔ (∀ j < 0, y.coeff j = 0) ∧ ∀ j : ℕ, j ≤ k →
    y.coeff j ∈ H (if j = 0 then m else m - 1) :=
  Iff.rfl

/-- The constants in step `m`. -/
theorem C_mem_taylorLE {y : E} (hy : y ∈ H m) (k : ℕ) : C y ∈ taylorLE H k m := by
  refine ⟨fun j hj => coeff_single_of_ne hj.ne, fun j _ => ?_⟩
  split_ifs with h
  · rw [h, Nat.cast_zero, C_apply, coeff_single_same]
    exact hy
  · rw [C_apply, coeff_single_of_ne (by omega)]
    exact zero_mem _

/-- The rational numbers. -/
theorem algebraMap_mem_taylorLE [Algebra ℚ E] (hq : ∀ q : ℚ, algebraMap ℚ E q ∈ H 0) (q : ℚ)
    (k : ℕ) : algebraMap ℚ (LaurentSeries E) q ∈ taylorLE H k 0 := by
  have h := C_mem_taylorLE (hq q) k
  rw [eq_ratCast] at h ⊢
  rwa [map_ratCast] at h

/-- A series with a value in step `m`. -/
theorem mem_taylorLE_zero {y₀ : E} (h : TorusKnot.Specializes y y₀) (h0 : y₀ ∈ H m) :
    y ∈ taylorLE H 0 m := by
  obtain ⟨φ, rfl, rfl⟩ := h
  refine mem_taylorLE.2 ⟨fun j hj => (PowerSeries.coeff_coe _ _).trans (if_pos hj), fun j hj => ?_⟩
  obtain rfl : j = 0 := by omega
  rw [if_pos rfl, ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact h0

/-- The derivative of a series, coefficient by coefficient. -/
theorem coeff_derivationT [Algebra ℚ E] (y : LaurentSeries E) (j : ℤ) :
    (LaurentSeries.derivationT ℚ E y).coeff j = ((j + 1 : ℤ) : E) * y.coeff (j + 1) := by
  rw [LaurentSeries.derivationT_apply, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_coeff, Nat.cast_one, Ring.choose_one_right, zsmul_eq_mul]

/-- **One coefficient more**, from the derivative. -/
theorem mem_taylorLE_succ [Algebra ℚ E] [SetLike.GradedMul H] (hq : ∀ q : ℚ, algebraMap ℚ E q ∈ H 0)
    (hy : y ∈ taylorLE H k m)
    (h : LaurentSeries.derivationT ℚ E y ∈ taylorLE H k (if k = 0 then m - 1 else m)) :
    y ∈ taylorLE H (k + 1) m := by
  have h0 : (LaurentSeries.derivationT ℚ E y).coeff k ∈ H (m - 1) := by
    have h1 := (mem_taylorLE.1 h).2 k le_rfl
    split_ifs at h1 <;> exact h1
  refine mem_taylorLE.2 ⟨hy.1, fun i hi => ?_⟩
  rcases Nat.lt_or_ge k i with h1 | h1
  · obtain rfl : i = k + 1 := by omega
    have := algebraRat.charZero E
    have e : algebraMap ℚ E (k + 1)⁻¹ = ((k + 1 : ℤ) : E)⁻¹ := by simp
    have e0 : ((k + 1 : ℤ) : E) ≠ 0 := by exact_mod_cast k.succ_ne_zero
    have h2 := SetLike.GradedMul.mul_mem (hq (k + 1)⁻¹) h0
    rwa [coeff_derivationT, zero_add, e, inv_mul_cancel_left₀ e0] at h2
  · exact hy.2 i h1

/-- The weight `β - 1 - a` at `β = 0`. -/
theorem specializes_weight (a : E) :
    TorusKnot.Specializes (single 1 1 - 1 - C a) (-1 - a) :=
  ⟨PowerSeries.X - 1 - PowerSeries.C a, by simp, by simp⟩

/-- The derivative of a constant. -/
theorem derivationT_C [Algebra ℚ E] (z : E) : LaurentSeries.derivationT ℚ E (C z) = 0 := by
  ext i
  rw [coeff_derivationT, C_apply, coeff_single, coeff_zero]
  split_ifs with h1
  · rw [h1, Int.cast_zero, zero_mul]
  · rw [mul_zero]

/-- The weight moves with speed one. -/
theorem derivationT_weight [Algebra ℚ E] (a : E) :
    LaurentSeries.derivationT ℚ E (single 1 1 - 1 - C a) = 1 := by
  rw [← map_one C, map_sub, map_sub, derivationT_C, derivationT_C, sub_zero, sub_zero]
  ext i
  rw [coeff_derivationT, coeff_single, map_one, coeff_one]
  split_ifs with h1 h2 h2
  · simp [h2]
  · omega
  · omega
  · rw [mul_zero]

variable (hH : Monotone H)
include hH

/-- The steps grow. -/
theorem taylorLE_mono : Monotone (taylorLE H k) :=
  fun _ _ h _ hy => ⟨hy.1, fun j hj => hH (by split_ifs <;> omega) (hy.2 j hj)⟩

/-- **Products.** -/
theorem gradedMul_taylorLE [SetLike.GradedMul H] (k : ℕ) : SetLike.GradedMul (taylorLE H k) where
  mul_mem m n y z hy hz := by
    have h0 (p : ℤ × ℤ) : (p.1 < 0 → y.coeff p.1 * z.coeff p.2 = 0) ∧
        (p.2 < 0 → y.coeff p.1 * z.coeff p.2 = 0) :=
      ⟨fun h => by rw [hy.1 _ h, zero_mul], fun h => by rw [hz.1 _ h, mul_zero]⟩
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [HahnSeries.coeff_mul]
      refine sum_eq_zero fun p hp => ?_
      have h := (mem_antidiagonal.1 hp).2.2
      rcases lt_or_ge p.1 0 with h1 | h1
      exacts [(h0 p).1 h1, (h0 p).2 (by omega)]
    · rw [HahnSeries.coeff_mul]
      refine sum_mem fun p hp => ?_
      have h := (mem_antidiagonal.1 hp).2.2
      rcases lt_or_ge p.1 0 with h1 | h1
      · exact (h0 p).1 h1 ▸ zero_mem _
      rcases lt_or_ge p.2 0 with h2 | h2
      · exact (h0 p).2 h2 ▸ zero_mem _
      obtain ⟨i, h3⟩ := Int.eq_ofNat_of_zero_le h1
      obtain ⟨i', h4⟩ := Int.eq_ofNat_of_zero_le h2
      rw [h3, h4]
      exact hH (by split_ifs <;> omega)
        (SetLike.GradedMul.mul_mem (hy.2 i (by omega)) (hz.2 i' (by omega)))

/-- The inverse of a weight that moves with the variable. -/
theorem inv_C_add_single [SetLike.GradedMul H] {b : E} (hb : b ≠ 0) (hb' : b⁻¹ ∈ H (-1)) :
    (C b + single 1 1 : LaurentSeries E) ≠ 0 ∧
      ∀ k, (C b + single 1 1 : LaurentSeries E)⁻¹ ∈ taylorLE H k (-1) := by
  set f : PowerSeries E := PowerSeries.mk fun n => (-1) ^ n * b⁻¹ ^ (n + 1) with hf
  have h : (C b + single 1 1) * ofPowerSeries ℤ E f = 1 := by
    have h1 : C b + single 1 1 = ofPowerSeries ℤ E (PowerSeries.C b + PowerSeries.X) := by simp
    rw [h1, ← map_mul, ← map_one (ofPowerSeries ℤ E)]
    congr 1
    ext n
    cases n with
    | zero => simp [hb, hf]
    | succ n =>
      rw [add_mul, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_one, if_neg n.succ_ne_zero]
      linear_combination (-(-1) ^ n * b⁻¹ ^ (n + 1)) * mul_inv_cancel₀ hb
  refine ⟨left_ne_zero_of_mul_eq_one h, fun k => ?_⟩
  rw [inv_eq_of_mul_eq_one_right h]
  refine ⟨fun j hj => (PowerSeries.coeff_coe _ _).trans (if_pos hj), fun j hj => ?_⟩
  have hp (n : ℕ) : b⁻¹ ^ (n + 1) ∈ H (-(n + 1)) := by
    induction n with
    | zero => simpa using hb'
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ, neg_add]
      exact SetLike.GradedMul.mul_mem ih hb'
  have h2 : b⁻¹ ^ (j + 1) ∈ H (if j = 0 then -1 else -1 - 1) := hH (by split_ifs <;> omega) (hp j)
  rw [ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
  rcases neg_one_pow_eq_or E j with h3 | h3
  · rwa [h3, one_mul]
  · rw [h3, neg_one_mul]
    exact neg_mem h2

/-- **The inverse of the weight**, and of its sums with rational numbers. -/
theorem inv_weight_add [Algebra ℚ E] [SetLike.GradedMul H] {a : E}
    (has : ∀ s : ℚ, a + s ≠ 0 ∧ (a + s)⁻¹ ∈ H (-1)) (s : ℚ) :
    single 1 1 - 1 - C a + (s : LaurentSeries E) ≠ 0 ∧
      ∀ k, (single 1 1 - 1 - C a + (s : LaurentSeries E))⁻¹ ∈ taylorLE H k (-1) := by
  have h := has (1 - s)
  have h1 := inv_C_add_single hH (neg_ne_zero.2 h.1) (inv_neg (a := a + (1 - s : ℚ)) ▸ neg_mem h.2)
  have := algebraRat.charZero E
  have e : -(a + (1 - s : ℚ)) = s - 1 - a := by
    push_cast
    ring
  have e' : C (s - 1 - a) + single 1 1 = single 1 1 - 1 - C a + (s : LaurentSeries E) := by
    rw [map_sub, map_sub, map_ratCast, map_one]
    ring
  rwa [e, e'] at h1

end GromovWitten.AnyLift
