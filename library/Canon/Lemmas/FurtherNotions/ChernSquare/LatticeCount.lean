/-
Lattice points of a box below a line.
-/
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Lattice points below a line

For coprime `p` and `q` the numbers `p (m + 1) + q (n + 1)` with `m < q` and `n < p` are different,
every number between `p q` and `p q + p + q` is among them, and opposite points of the box have
values with the sum `2 p q + p + q`.  So `(p - 1) (q - 1) / 2 + i` of them are at most `p q + i`.

## Main definitions

* `FurtherNotions.ChernSquare.boxPoints p q N`: the points of the box with values up to `N`.

## Main results

* `FurtherNotions.ChernSquare.two_mul_card_boxPoints`: their number for `N = p q + i`, `i < p + q`.
-/

open Finset

namespace FurtherNotions.ChernSquare

variable {p q : ℕ}

/-- The value of a point of the box. -/
def boxValue (p q : ℕ) (x : ℕ × ℕ) : ℕ := p * x.1 + q * x.2 + p + q

/-- The points of the box with values up to `N`. -/
def boxPoints (p q N : ℕ) : Finset (ℕ × ℕ) :=
  (range q ×ˢ range p).filter fun x => boxValue p q x ≤ N

/-- The points of the box with small values. -/
theorem mem_boxPoints {N : ℕ} {x : ℕ × ℕ} :
    x ∈ boxPoints p q N ↔ (x.1 < q ∧ x.2 < p) ∧ boxValue p q x ≤ N := by
  rw [boxPoints, mem_filter, mem_product, mem_range, mem_range]

/-- Points of the box with equal values are equal. -/
theorem boxValue_injOn (h : p.Coprime q) :
    Set.InjOn (boxValue p q) (range q ×ˢ range p : Finset (ℕ × ℕ)) := by
  rintro ⟨m, n⟩ hx ⟨m', n'⟩ hy e
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
  have e' : p * m + q * n = p * m' + q * n' := by
    simp only [boxValue] at e
    omega
  have h1 : m = m' := by
    have : p * m ≡ p * m' [MOD q] := by
      have e1 : (p * m + q * n) % q = (p * m' + q * n') % q := by rw [e']
      simpa [Nat.ModEq] using e1
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_left_of_coprime h.symm this) hx.1 hy.1
  subst h1
  have : q * n = q * n' := by omega
  rw [Nat.eq_of_mul_eq_mul_left (by omega) this]

/-- Every number close below `p q + p + q` is a value. -/
theorem exists_boxValue_eq (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) {k : ℕ} (h1 : p * q < k)
    (h2 : k < p * q + p + q) : ∃ x ∈ range q ×ˢ range p, boxValue p q x = k := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * p + b * q = 1 := Int.isCoprime_iff_gcd_eq_one.2 h
  set K : ℤ := k - p - q with hK
  set m : ℤ := a * K % q with hm
  set n : ℤ := p * (a * K / q) + b * K with hn
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have m0 : 0 ≤ m := Int.emod_nonneg _ hq'.ne'
  have m1 : m < q := Int.emod_lt_of_pos _ hq'
  have e : p * m + q * n = K := by
    have := Int.emod_add_mul_ediv (a * K) q
    linear_combination p * this + K * hab
  have h1' : (p * q : ℤ) < k := by exact_mod_cast h1
  have h2' : (k : ℤ) < p * q + p + q := by exact_mod_cast h2
  have n0 : 0 ≤ n := by
    by_contra hneg
    nlinarith
  have n1 : n < p := by
    by_contra hneg
    nlinarith
  lift m to ℕ using m0 with m'
  lift n to ℕ using n0 with n'
  refine ⟨(m', n'), mem_product.2 ⟨mem_range.2 (by exact_mod_cast m1),
    mem_range.2 (by exact_mod_cast n1)⟩, ?_⟩
  have : (boxValue p q (m', n') : ℤ) = k := by
    simp only [boxValue]
    push_cast
    linarith
  exact_mod_cast this

/-- Close below `p q + p + q` the number of points grows by one with each value. -/
theorem card_boxPoints_add (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) {i : ℕ} (hi : i < p + q) :
    (boxPoints p q (p * q + i)).card = (boxPoints p q (p * q)).card + i := by
  have hsub : boxPoints p q (p * q) ⊆ boxPoints p q (p * q + i) := fun x hx => by
    rw [mem_boxPoints] at hx ⊢
    exact ⟨hx.1, by omega⟩
  have himg : (boxPoints p q (p * q + i) \ boxPoints p q (p * q)).image (boxValue p q) =
      Ioc (p * q) (p * q + i) := by
    ext k
    simp only [mem_image, mem_sdiff, mem_boxPoints, mem_Ioc, not_and, not_le]
    constructor
    · rintro ⟨x, ⟨⟨hx, h1⟩, h2⟩, rfl⟩
      exact ⟨h2 hx, h1⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨x, hx, rfl⟩ := exists_boxValue_eq hp hq h h1 (by omega)
      rw [mem_product, mem_range, mem_range] at hx
      exact ⟨x, ⟨⟨hx, h2⟩, fun _ => h1⟩, rfl⟩
  have hcard := card_image_of_injOn ((boxValue_injOn h).mono fun x hx =>
    (filter_subset _ _ (mem_sdiff.1 hx).1 : x ∈ range q ×ˢ range p) :
    Set.InjOn (boxValue p q) (boxPoints p q (p * q + i) \ boxPoints p q (p * q) : Finset _))
  rw [himg, Nat.card_Ioc, Nat.add_sub_cancel_left] at hcard
  have := card_sdiff_add_card_eq_card hsub
  omega

/-- Opposite points of the box have opposite values. -/
theorem boxValue_flip {x : ℕ × ℕ} (hm : x.1 < q) (hn : x.2 < p) :
    boxValue p q (q - 1 - x.1, p - 1 - x.2) + boxValue p q x = 2 * (p * q) + p + q := by
  obtain ⟨m, n⟩ := x
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt hm
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt hn
  dsimp only
  rw [show m + a + 1 - 1 - m = a by omega, show n + b + 1 - 1 - n = b by omega]
  simp only [boxValue]
  ring

/-- **The number of the points of the box with small values.** -/
theorem two_mul_card_boxPoints (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) {i : ℕ}
    (hi : i < p + q) : 2 * ((boxPoints p q (p * q + i)).card : ℤ) = (p - 1) * (q - 1) + 2 * i := by
  have hflip : (boxPoints p q (p * q)).card =
      ((range q ×ˢ range p) \ boxPoints p q (p * q + (p + q - 1))).card := by
    have key : ∀ x : ℕ × ℕ, x.1 < q ∧ x.2 < p → (q - 1 - x.1 < q ∧ p - 1 - x.2 < p) ∧
        (q - 1 - (q - 1 - x.1), p - 1 - (p - 1 - x.2)) = x := fun x hx =>
      ⟨⟨by omega, by omega⟩, Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩
    refine card_bij' (fun x _ => (q - 1 - x.1, p - 1 - x.2)) (fun x _ => (q - 1 - x.1, p - 1 - x.2))
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨hx, h1⟩ := mem_boxPoints.1 hx
      have h2 := boxValue_flip hx.1 hx.2
      rw [mem_sdiff, mem_boxPoints, mem_product, mem_range, mem_range]
      exact ⟨(key x hx).1, fun h3 => by omega⟩
    · rw [mem_sdiff, mem_boxPoints, mem_product, mem_range, mem_range] at hx
      have h2 := boxValue_flip hx.1.1 hx.1.2
      exact mem_boxPoints.2 ⟨(key x hx.1).1, by
        by_contra h3
        exact hx.2 ⟨hx.1, by omega⟩⟩
    · exact (key x (mem_boxPoints.1 hx).1).2
    · rw [mem_sdiff, mem_product, mem_range, mem_range] at hx
      exact (key x hx.1).2
  have hall := card_sdiff_add_card_eq_card
    (show boxPoints p q (p * q + (p + q - 1)) ⊆ range q ×ˢ range p from filter_subset _ _)
  rw [← hflip, card_boxPoints_add hp hq h (by omega), card_product, card_range, card_range] at hall
  rw [card_boxPoints_add hp hq h hi]
  zify [show 1 ≤ p + q by omega] at hall
  push_cast
  linarith

end FurtherNotions.ChernSquare
