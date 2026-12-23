import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Finiteness
import Mathlib.Tactic.Ring

/-!
# The Klein bottle monoid

The monoid with generators `a` and `b` and the relation `b * a * b = a` is the monoid of positive
elements for a left-invariant total order on the fundamental group of the Klein bottle. Its
elements are the products `a ^ p * b ^ q` with `p > 0` and an integer `q`, and the powers `b ^ q`
with `q ≥ 0`; here `a ^ p * b ^ q` is the pair `(p, q)`. The monoid is cancellative, and both of
its divisibility orders are total, but it has no norm: `a` is a product with arbitrarily many
factors `b`.

* `Published.Garside.KleinBottle`: the monoid, and its generators `a` and `b`.
* `Published.Garside.KleinBottle.dvd_iff`, `Published.Garside.KleinBottle.exists_mul_eq_iff`: the
  two divisibility orders.
* `Published.Garside.KleinBottle.left_lattice`, `Published.Garside.KleinBottle.right_lattice`:
  both are lattices.
* `Published.Garside.KleinBottle.closure_eq_top`: the two generators generate the monoid.
* `Published.Garside.KleinBottle.dvd_a_mul_a_iff`: the left divisors of `a ^ 2` are its right
  divisors.
-/

namespace Published.Garside

/-- The Klein bottle monoid: the pairs `(p, q)` of a natural number and an integer, where `q ≥ 0`
if `p = 0`. The pair `(p, q)` stands for `a ^ p * b ^ q`. -/
@[ext]
structure KleinBottle where
  /-- The exponent of `a`. -/
  p : ℕ
  /-- The exponent of `b`. -/
  q : ℤ
  /-- Without a factor `a`, the exponent of `b` is not negative. -/
  nonneg : p = 0 → 0 ≤ q

namespace KleinBottle

/-- The product of the Klein bottle monoid, in which `b ^ q * a ^ r = a ^ r * b ^ ((-1) ^ r * q)`. -/
instance : Monoid KleinBottle where
  mul x y := ⟨x.p + y.p, (-1) ^ y.p * x.q + y.q, fun h => by
    have h1 := x.nonneg (by omega)
    have h2 := y.nonneg (by omega)
    rw [show y.p = 0 by omega, pow_zero, one_mul]
    omega⟩
  one := ⟨0, 0, fun _ => le_rfl⟩
  mul_assoc x y z := KleinBottle.ext (Nat.add_assoc _ _ _) (by
    change (-1) ^ z.p * ((-1) ^ y.p * x.q + y.q) + z.q =
      (-1) ^ (y.p + z.p) * x.q + ((-1) ^ z.p * y.q + z.q)
    ring)
  one_mul x := KleinBottle.ext (Nat.zero_add _) (by
    change (-1) ^ x.p * (0 : ℤ) + x.q = x.q
    ring)
  mul_one x := KleinBottle.ext (Nat.add_zero _) (by
    change (-1) ^ 0 * x.q + 0 = x.q
    ring)

/-- The generator `a`. -/
def a : KleinBottle := ⟨1, 0, fun _ => le_rfl⟩

/-- The generator `b`. -/
def b : KleinBottle := ⟨0, 1, fun _ => by decide⟩

/-- The exponent of `a` in a product. -/
theorem p_mul (x y : KleinBottle) : (x * y).p = x.p + y.p := rfl

/-- The exponent of `b` in a product. -/
theorem q_mul (x y : KleinBottle) : (x * y).q = (-1) ^ y.p * x.q + y.q := rfl

/-- The defining relation. -/
theorem b_mul_a_mul_b : b * a * b = a := KleinBottle.ext rfl (by decide)

/-- The generator `b` is not the identity. -/
theorem b_ne_one : b ≠ 1 := fun h => absurd (congrArg q h) (by decide)

/-- The Klein bottle monoid is cancellative. -/
theorem cancel (x y y' z : KleinBottle) (h : x * y * z = x * y' * z) : y = y' := by
  have h1 := congrArg p h
  have h2 := congrArg q h
  simp only [p_mul, q_mul] at h1 h2
  have h3 : y.p = y'.p := by omega
  rw [h3] at h2
  have h4 : ((-1) ^ z.p : ℤ) ≠ 0 := pow_ne_zero _ (by decide)
  exact KleinBottle.ext h3 (add_left_cancel (mul_left_cancel₀ h4 (add_right_cancel h2)))

/-- Left divisibility in the Klein bottle monoid is the lexicographic order. -/
theorem dvd_iff (x y : KleinBottle) : x ∣ y ↔ x.p < y.p ∨ x.p = y.p ∧ x.q ≤ y.q := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [p_mul, q_mul]
    rcases Nat.eq_zero_or_pos c.p with h | h
    · have := c.nonneg h
      rw [h, pow_zero, one_mul]
      omega
    · omega
  · intro h
    refine ⟨⟨y.p - x.p, y.q - (-1) ^ (y.p - x.p) * x.q, fun h0 => ?_⟩, KleinBottle.ext ?_ ?_⟩
    · rw [h0, pow_zero, one_mul]
      omega
    · change y.p = x.p + (y.p - x.p)
      omega
    · rw [q_mul]
      ring

/-- Right divisibility in the Klein bottle monoid is the lexicographic order, where the exponent
of `b` is taken with the sign `(-1) ^ p`. -/
theorem exists_mul_eq_iff (x y : KleinBottle) :
    (∃ c, c * x = y) ↔ x.p < y.p ∨ x.p = y.p ∧ (-1) ^ x.p * x.q ≤ (-1) ^ x.p * y.q := by
  have hsq : ((-1) ^ x.p * (-1) ^ x.p : ℤ) = 1 := by
    rw [← mul_pow]
    simp
  constructor
  · rintro ⟨c, rfl⟩
    rw [p_mul, q_mul]
    rcases Nat.eq_zero_or_pos c.p with h | h
    · have h0 := c.nonneg h
      refine Or.inr ⟨by omega, ?_⟩
      rw [mul_add, ← mul_assoc, hsq, one_mul]
      omega
    · omega
  · intro h
    refine ⟨⟨y.p - x.p, (-1) ^ x.p * (y.q - x.q), fun h0 => ?_⟩, KleinBottle.ext ?_ ?_⟩
    · rw [mul_sub]
      omega
    · change y.p - x.p + x.p = y.p
      omega
    · rw [q_mul, ← mul_assoc, hsq]
      ring

/-- Left divisibility in the Klein bottle monoid is the order of a lattice. -/
theorem left_lattice : ∃ L : Lattice KleinBottle, ∀ x y : KleinBottle, L.le x y ↔ x ∣ y := by
  have hinj : Function.Injective fun x : KleinBottle => toLex (x.p, x.q) := fun x y h =>
    KleinBottle.ext (Prod.ext_iff.1 (toLex_inj.1 h)).1 (Prod.ext_iff.1 (toLex_inj.1 h)).2
  refine ⟨(LinearOrder.lift' _ hinj).toLattice, fun x y => ?_⟩
  rw [dvd_iff]
  exact Prod.Lex.toLex_le_toLex

/-- Right divisibility in the Klein bottle monoid is the order of a lattice. -/
theorem right_lattice :
    ∃ L : Lattice KleinBottle, ∀ x y : KleinBottle, L.le x y ↔ ∃ c, c * x = y := by
  have hinj : Function.Injective fun x : KleinBottle => toLex (x.p, (-1) ^ x.p * x.q) := by
    intro x y h
    have h1 : x.p = y.p := (Prod.ext_iff.1 (toLex_inj.1 h)).1
    have h2 : (-1) ^ x.p * x.q = (-1) ^ y.p * y.q := (Prod.ext_iff.1 (toLex_inj.1 h)).2
    rw [h1] at h2
    exact KleinBottle.ext h1 (mul_left_cancel₀ (pow_ne_zero _ (by decide)) h2)
  refine ⟨(LinearOrder.lift' _ hinj).toLattice, fun x y => ?_⟩
  rw [exists_mul_eq_iff]
  refine Prod.Lex.toLex_le_toLex.trans (or_congr Iff.rfl (and_congr_right fun h => ?_))
  change x.p = y.p at h
  rw [h]

/-- The powers of `b`. -/
theorem b_pow (k : ℕ) : b ^ k = ⟨0, k, fun _ => Int.natCast_nonneg k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih]
    refine KleinBottle.ext rfl ?_
    rw [q_mul]
    simp [b]

/-- The generators generate the Klein bottle monoid. -/
theorem closure_eq_top : Submonoid.closure {a, b} = ⊤ := by
  rw [eq_top_iff]
  have ha : a ∈ Submonoid.closure {a, b} := Submonoid.subset_closure (by simp)
  have hb : ∀ k : ℕ, b ^ k ∈ Submonoid.closure {a, b} := fun k =>
    Submonoid.pow_mem _ (Submonoid.subset_closure (by simp)) k
  rintro ⟨p, q, h⟩ -
  induction p generalizing q with
  | zero =>
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (h rfl)
    exact b_pow k ▸ hb k
  | succ p ih =>
    have h1 := ih 0 fun _ => le_rfl
    rcases Int.eq_nat_or_neg q with ⟨k, rfl | rfl⟩
    · have h2 : (⟨p + 1, k, h⟩ : KleinBottle) = ⟨p, 0, fun _ => le_rfl⟩ * (a * b ^ k) := by
        rw [b_pow]
        refine KleinBottle.ext ?_ ?_ <;> simp [p_mul, q_mul, a]
      rw [h2]
      exact Submonoid.mul_mem _ h1 (Submonoid.mul_mem _ ha (hb k))
    · have h2 : (⟨p + 1, -k, h⟩ : KleinBottle) = ⟨p, 0, fun _ => le_rfl⟩ * (b ^ k * a) := by
        rw [b_pow]
        refine KleinBottle.ext ?_ ?_ <;> simp [p_mul, q_mul, a]
      rw [h2]
      exact Submonoid.mul_mem _ h1 (Submonoid.mul_mem _ (hb k) ha)

/-- The element `a ^ 2` is central, so that its left divisors are its right divisors. -/
theorem dvd_a_mul_a_iff (x : KleinBottle) : x ∣ a * a ↔ ∃ c, c * x = a * a := by
  rw [dvd_iff, exists_mul_eq_iff]
  refine or_congr Iff.rfl (and_congr_right fun h => ?_)
  change x.p = 2 at h
  rw [h]
  simp

end KleinBottle

end Published.Garside
