/-
The carry 3-cocycles of a finite cyclic group.
-/
import Canon.GroupCohomology.Cocycle3
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# The carry cocycles of a finite cyclic group

Let `n ≥ 1`, and let `ζ` be an element of a commutative group with `ζ ^ n = 1`. Write `ā` for
the representative of `a : ℤ/n` among `0, …, n - 1`.

* `groupCohomology.carryCocycle₃ n ζ`: the function `(a, b, c) ↦ ζ ^ (ā * ⌊(b̄ + c̄) / n⌋)` on the
  cyclic group with `n` elements, written multiplicatively: it is `ζ ^ ā` when adding `b̄` and
  `c̄` produces a carry, and `1` otherwise.
* `groupCohomology.isNormalizedMulCocycle₃_carryCocycle₃`: it is a normalized 3-cocycle.
* `groupCohomology.prod_carryCocycle₃_one`, `groupCohomology.prod_carryCocycle₃_pow`: the
  product of its values at `(1, k, 1)` over `k = 0, …, n - 1` is `ζ`; in multiplicative notation
  these are the values at `(g, g ^ k, g)` for the generator `g`.
-/

namespace groupCohomology

variable {M : Type*} [CommGroup M]

/-- The carry cocycle of the cyclic group with `n` elements given by `ζ`: its value at
`(a, b, c)` is the power of `ζ` with exponent the representative of `a` times the carry of the
addition of the representatives of `b` and `c`. -/
def carryCocycle₃ (n : ℕ) (ζ : M) (a b c : Multiplicative (ZMod n)) : M :=
  ζ ^ (a.toAdd.val * ((b.toAdd.val + c.toAdd.val) / n))

/-- The carries of `y + z`, then `+ w`, add up to the quotient of `y + z + w` by `n`. -/
theorem add_div_add_mod_add_div {n : ℕ} (hn : 0 < n) (y z w : ℕ) :
    (y + z) / n + ((y + z) % n + w) / n = (y + z + w) / n := by
  conv_rhs => rw [← Nat.div_add_mod (y + z) n]
  rw [add_assoc, Nat.mul_add_div hn]

/-- The carry cocycle is a 3-cocycle when `ζ ^ n = 1`. -/
theorem isMulCocycle₃_carryCocycle₃ {n : ℕ} [NeZero n] {ζ : M} (hζ : ζ ^ n = 1) :
    IsMulCocycle₃B (carryCocycle₃ n ζ) := by
  intro a b c d
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  simp only [carryCocycle₃, ← pow_add, toAdd_mul, ZMod.val_add]
  generalize a.toAdd.val = x
  generalize b.toAdd.val = y
  generalize c.toAdd.val = z
  generalize d.toAdd.val = w
  have h1 := add_div_add_mod_add_div hn y z w
  have h2 := add_div_add_mod_add_div hn z w y
  have h3 : z + w + y = y + z + w := by ring
  have h4 : (z + w) % n + y = y + (z + w) % n := add_comm _ _
  rw [h3, h4] at h2
  have h5 := Nat.div_add_mod (x + y) n
  have key : x * ((y + z) / n) + x * (((y + z) % n + w) / n) + y * ((z + w) / n) =
      (x + y) % n * ((z + w) / n) + x * ((y + (z + w) % n) / n) +
        n * ((x + y) / n * ((z + w) / n)) := by
    have e1 : x * ((y + z) / n) + x * (((y + z) % n + w) / n) = x * ((y + z + w) / n) := by
      rw [← mul_add, h1]
    have e2 : x * ((y + (z + w) % n) / n) = x * ((y + z + w) / n) - x * ((z + w) / n) := by
      rw [← h2, mul_add, Nat.add_sub_cancel_left]
    have e3 : x * ((z + w) / n) ≤ x * ((y + z + w) / n) := by
      rw [← h2, mul_add]
      exact Nat.le_add_right _ _
    have e4 : (x + y) % n * ((z + w) / n) + n * ((x + y) / n * ((z + w) / n)) =
        (x + y) * ((z + w) / n) := by
      rw [← mul_assoc, ← add_mul, add_comm, h5]
    rw [e1, e2]
    calc x * ((y + z + w) / n) + y * ((z + w) / n)
        = (x + y) * ((z + w) / n) + (x * ((y + z + w) / n) - x * ((z + w) / n)) := by
          rw [add_mul]
          omega
      _ = (x + y) % n * ((z + w) / n) + (x * ((y + z + w) / n) - x * ((z + w) / n)) +
            n * ((x + y) / n * ((z + w) / n)) := by
          rw [← e4]
          ring
  rw [key, pow_add _ _ (n * _), pow_mul, hζ, one_pow, mul_one]

/-- The carry cocycle is normalized: it is `1` when its middle argument is the identity. -/
theorem carryCocycle₃_one_mid {n : ℕ} [NeZero n] (ζ : M) (a c : Multiplicative (ZMod n)) :
    carryCocycle₃ n ζ a 1 c = 1 := by
  have h : (c.toAdd.val) / n = 0 := Nat.div_eq_of_lt (ZMod.val_lt _)
  rw [carryCocycle₃, toAdd_one, ZMod.val_zero, zero_add, h, mul_zero, pow_zero]

/-- The carry cocycle is a normalized 3-cocycle when `ζ ^ n = 1`. -/
theorem isNormalizedMulCocycle₃_carryCocycle₃ {n : ℕ} [NeZero n] {ζ : M} (hζ : ζ ^ n = 1) :
    IsNormalizedMulCocycle₃ (carryCocycle₃ n ζ) :=
  ⟨isMulCocycle₃_carryCocycle₃ hζ, carryCocycle₃_one_mid ζ⟩

/-- The product of the values of the carry cocycle at `(1, k, 1)`, for `k = 0, …, n - 1`, is
`ζ`: only `k = n - 1` produces a carry. -/
theorem prod_carryCocycle₃_one {n : ℕ} [NeZero n] {ζ : M} (hζ : ζ ^ n = 1) :
    ∏ k ∈ Finset.range n, carryCocycle₃ n ζ (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd (k : ZMod n)) (Multiplicative.ofAdd 1) = ζ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have key : ∀ k ∈ Finset.range n, carryCocycle₃ n ζ (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd (k : ZMod n)) (Multiplicative.ofAdd 1) =
        if k = n - 1 then ζ else 1 := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    rw [carryCocycle₃, toAdd_ofAdd, toAdd_ofAdd, ZMod.val_one_eq_one_mod, ZMod.val_cast_of_lt hk']
    by_cases h1 : n = 1
    · subst h1
      have h0 : ζ = 1 := by rwa [pow_one] at hζ
      rw [h0, one_pow]
      split_ifs <;> rfl
    · have h2 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h2, one_mul]
      split_ifs with h
      · have h3 : (k + 1) / n = 1 := by
          rw [h, Nat.sub_add_cancel hn]
          exact Nat.div_self hn
        rw [h3, pow_one]
      · have h3 : (k + 1) / n = 0 := Nat.div_eq_of_lt (by omega)
        rw [h3, pow_zero]
  rw [Finset.prod_congr rfl key, Finset.prod_ite_eq', if_pos (Finset.mem_range.2 (by omega))]

/-- The product of the values of the carry cocycle at `(g, g ^ j, g)`, for the generator `g` of
the cyclic group and `j = 0, …, n - 1`, is `ζ`. -/
theorem prod_carryCocycle₃_pow {n : ℕ} [NeZero n] {ζ : M} (hζ : ζ ^ n = 1) :
    ∏ j ∈ Finset.range n, carryCocycle₃ n ζ (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd (1 : ZMod n) ^ j) (Multiplicative.ofAdd 1) = ζ := by
  have h : ∀ j : ℕ, Multiplicative.ofAdd (1 : ZMod n) ^ j = Multiplicative.ofAdd (j : ZMod n) := by
    intro j
    rw [← ofAdd_nsmul, nsmul_one]
  simp only [h]
  exact prod_carryCocycle₃_one hζ

end groupCohomology
