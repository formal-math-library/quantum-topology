/-
The Alexander polynomial from the torsion of a lens space surgery.
-/
import Canon.Lemmas.FloerLinks.Greene.ClassOfTorsion

/-!
# The torsion of the lens space determines the polynomial

The identity `Δ(t) (t ^ a - 1) (t ^ (q a) - 1) = ± t ^ j (t - 1) ^ 2` at the `p`-th roots of unity
depends on the pair `(a, q a)` only modulo `p`, up to one sign and up to the order.  With Walker's
`Γ` it fixes the periodised torsion coefficients, hence the normalised Alexander polynomial once
its degree is at most `p / 2`.  A class of the Berge list equal to `± a ^ ± 1` has such a pair for
`q` or its inverse.

## Main results

* `FloerLinks.Greene.class_trans`: being `± a ^ ± 1` passes along.
* `FloerLinks.Greene.exists_parameter_of_class`: the parameter that goes with the class.
* `FloerLinks.Greene.exists_torsion_congr`: the identity for an equivalent pair.
* `FloerLinks.Greene.eq_of_torsion`: the uniqueness.
-/

open LaurentPolynomial
open scoped LaurentPolynomial

namespace FloerLinks.Greene

open Finset _root_.Greene

variable {p : ℕ} {q a : ℤ}

/-- If `k₂` is `± k ^ ± 1` and `k` is `± a ^ ± 1` modulo `p`, then `k₂` is `± a ^ ± 1`. -/
theorem class_trans {k k₂ : ℤ}
    (h₂ : (p : ℤ) ∣ k₂ - k ∨ (p : ℤ) ∣ k₂ + k ∨ (p : ℤ) ∣ k₂ * k - 1 ∨ (p : ℤ) ∣ k₂ * k + 1)
    (h : (p : ℤ) ∣ k - a ∨ (p : ℤ) ∣ k + a ∨ (p : ℤ) ∣ k * a - 1 ∨ (p : ℤ) ∣ k * a + 1) :
    (p : ℤ) ∣ k₂ - a ∨ (p : ℤ) ∣ k₂ + a ∨ (p : ℤ) ∣ k₂ * a - 1 ∨ (p : ℤ) ∣ k₂ * a + 1 := by
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_one, sub_eq_zero, add_eq_zero_iff_eq_neg] at h₂ h ⊢
  set x : ZMod p := (k₂ : ZMod p)
  set y : ZMod p := (k : ZMod p)
  set z : ZMod p := (a : ZMod p)
  -- the unknown one is `± z` or has product `± 1` with it
  rcases h₂ with h₂ | h₂ | h₂ | h₂ <;> rcases h with h | h | h | h <;>
    first
      | simp [h₂, h]
      | simpa [h₂, h] using h₂
      | exact Or.inl (by linear_combination z * h₂ - x * h)
      | exact Or.inl (by linear_combination x * h - z * h₂)
      | exact Or.inr (Or.inl (by linear_combination z * h₂ - x * h))
      | exact Or.inr (Or.inl (by linear_combination x * h - z * h₂))
      | exact Or.inr (Or.inr (Or.inl (by linear_combination h₂ - x * h)))
      | exact Or.inr (Or.inr (Or.inl (by linear_combination x * h - h₂)))
      | exact Or.inr (Or.inr (Or.inr (by linear_combination h₂ - x * h)))
      | exact Or.inr (Or.inr (Or.inr (by linear_combination x * h - h₂)))

/-- A class congruent to `± a ^ ± 1` has a parameter `r`, congruent to `q` or its inverse, with
`r k ^ 2 ≡ -1`, and the pair `(k, r k)` is `± (a, q a)` up to the order. -/
theorem exists_parameter_of_class (hq : IsCoprime (p : ℤ) q) (ha : (p : ℤ) ∣ q * a ^ 2 + 1)
    {k : ℤ}
    (hk : (p : ℤ) ∣ k - a ∨ (p : ℤ) ∣ k + a ∨ (p : ℤ) ∣ k * a - 1 ∨ (p : ℤ) ∣ k * a + 1) :
    ∃ (r : ℤ) (s : ℤˣ), (r = q ∨ q * r ≡ 1 [ZMOD p]) ∧ (p : ℤ) ∣ r * k ^ 2 + 1 ∧
      ((k ≡ s * a [ZMOD p] ∧ r * k ≡ s * (q * a) [ZMOD p]) ∨
        (k ≡ s * (q * a) [ZMOD p] ∧ r * k ≡ s * a [ZMOD p])) := by
  have same : ∀ s : ℤˣ, k ≡ s * a [ZMOD p] → (p : ℤ) ∣ q * k ^ 2 + 1 ∧
      k ≡ s * a [ZMOD p] ∧ q * k ≡ s * (q * a) [ZMOD p] := fun s h => by
    refine ⟨?_, h, (h.mul_left q).trans (by rw [mul_left_comm])⟩
    have e := ((h.pow 2).mul_left q).add_right 1
    rw [mul_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, one_mul] at e
    exact Int.modEq_zero_iff_dvd.1 (e.trans (Int.modEq_zero_iff_dvd.2 ha))
  have swap : ∀ s : ℤˣ, k * a ≡ s [ZMOD p] → ∃ r : ℤ, q * r ≡ 1 [ZMOD p] ∧
      (p : ℤ) ∣ r * k ^ 2 + 1 ∧ k ≡ (-s : ℤˣ) * (q * a) [ZMOD p] ∧
        r * k ≡ (-s : ℤˣ) * a [ZMOD p] := fun s h => by
    obtain ⟨u, v, huv⟩ := hq
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.1 h
    have hk₁ : k ≡ (-s : ℤˣ) * (q * a) [ZMOD p] := Int.modEq_iff_dvd.2 ⟨-(q * a * d + k * c), by
      push_cast
      linear_combination -k * hc - q * a * hd⟩
    have hv : q * v ≡ 1 [ZMOD p] := Int.modEq_iff_dvd.2 ⟨u, by linear_combination -huv⟩
    have hk₂ : v * k ≡ (-s : ℤˣ) * a [ZMOD p] := by
      refine (hk₁.mul_left v).trans ?_
      rw [show v * ((-s : ℤˣ) * (q * a)) = q * v * ((-s : ℤˣ) * a) by ring]
      simpa using hv.mul_right ((-s : ℤˣ) * a)
    refine ⟨v, hv, Int.modEq_zero_iff_dvd.1 ?_, hk₁, hk₂⟩
    have e := (hk₂.mul hk₁).add_right 1
    rw [show v * k * k = v * k ^ 2 by ring,
      show (-s : ℤˣ) * a * ((-s : ℤˣ) * (q * a)) = ((-s : ℤˣ) : ℤ) ^ 2 * (q * a ^ 2) by ring,
      ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, one_mul] at e
    exact e.trans (Int.modEq_zero_iff_dvd.2 ⟨c, hc⟩)
  rcases hk with h | h | h | h
  · obtain ⟨h0, h1, h2⟩ := same 1 (by simpa using (Int.modEq_iff_dvd.2 h).symm)
    exact ⟨q, 1, Or.inl rfl, h0, Or.inl ⟨h1, h2⟩⟩
  · obtain ⟨h0, h1, h2⟩ := same (-1) (Int.modEq_iff_dvd.2 (by
      rw [dvd_sub_comm]; simpa using h))
    exact ⟨q, -1, Or.inl rfl, h0, Or.inl ⟨h1, h2⟩⟩
  · obtain ⟨r, hr, h0, h1, h2⟩ := swap 1 (by simpa using (Int.modEq_iff_dvd.2 h).symm)
    exact ⟨r, _, Or.inr hr, h0, Or.inr ⟨h1, h2⟩⟩
  · obtain ⟨r, hr, h0, h1, h2⟩ := swap (-1) (Int.modEq_iff_dvd.2 (by
      rw [dvd_sub_comm]; simpa using h))
    exact ⟨r, _, Or.inr hr, h0, Or.inr ⟨h1, h2⟩⟩

/-- A power of a `p`-th root of unity depends on the exponent modulo `p`. -/
theorem val_zpow_eq_of_modEq {t : ℂˣ} (ht : t ^ p = 1) {m n : ℤ} (h : m ≡ n [ZMOD p]) :
    (t : ℂ) ^ m = (t : ℂ) ^ n := by
  rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val]
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 h
  rw [show n = m + p * c by omega, zpow_add, zpow_mul, zpow_natCast, ht, one_zpow, mul_one]

/-- The torsion identity for the pair `(b, c)` gives it for the pair `± (b, c)`. -/
theorem exists_torsion_congr {Δ : ℤ[T;T⁻¹]} {ε : ℤˣ} {j b c : ℤ}
    (h : ∀ t : ℂˣ, t ^ p = 1 → eval₂ (Int.castRingHom ℂ) t Δ * ((t : ℂ) ^ b - 1) *
      ((t : ℂ) ^ c - 1) = ((ε : ℤ) : ℂ) * (t : ℂ) ^ j * ((t : ℂ) - 1) ^ 2)
    {s : ℤˣ} {x y : ℤ}
    (hxy : (b ≡ s * x [ZMOD p] ∧ c ≡ s * y [ZMOD p]) ∨
      (b ≡ s * y [ZMOD p] ∧ c ≡ s * x [ZMOD p])) :
    ∃ j' : ℤ, ∀ t : ℂˣ, t ^ p = 1 → eval₂ (Int.castRingHom ℂ) t Δ * ((t : ℂ) ^ x - 1) *
      ((t : ℂ) ^ y - 1) = ((ε : ℤ) : ℂ) * (t : ℂ) ^ j' * ((t : ℂ) - 1) ^ 2 := by
  refine ⟨if s = 1 then j else j + x + y, fun t ht => ?_⟩
  have key : eval₂ (Int.castRingHom ℂ) t Δ * ((t : ℂ) ^ ((s : ℤ) * x) - 1) *
      ((t : ℂ) ^ ((s : ℤ) * y) - 1) = ((ε : ℤ) : ℂ) * (t : ℂ) ^ j * ((t : ℂ) - 1) ^ 2 := by
    rcases hxy with ⟨hb, hc⟩ | ⟨hb, hc⟩ <;>
      rw [← val_zpow_eq_of_modEq ht hb, ← val_zpow_eq_of_modEq ht hc]
    · exact h t ht
    · rw [mul_right_comm, h t ht]
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using key
  · rw [if_neg (by decide)]
    simp only [Units.val_neg, Units.val_one, neg_mul, one_mul, zpow_neg] at key
    rw [zpow_add₀ t.ne_zero, zpow_add₀ t.ne_zero]
    have hx : (t : ℂ) ^ x ≠ 0 := zpow_ne_zero _ t.ne_zero
    have hy : (t : ℂ) ^ y ≠ 0 := zpow_ne_zero _ t.ne_zero
    field_simp at key
    linear_combination key

/-- **The torsion and Walker's `Γ` determine the polynomial**, the degree being at most half of
the period. -/
theorem eq_of_torsion (hp : 2 ≤ p) (hq : IsCoprime (p : ℤ) q) (ha : (p : ℤ) ∣ q * a ^ 2 + 1)
    {C C' : Type*} [TopologicalSpace C] [TopologicalSpace C'] {Δ Δ' : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial C Δ)
    (hΔ' : Alexander.IsNormalizedAlexanderPolynomial C' Δ')
    (hd : ∀ i, Δ.coeff i ≠ 0 → 2 * |i| ≤ (p : ℤ))
    (hd' : ∀ i, Δ'.coeff i ≠ 0 → 2 * |i| ≤ (p : ℤ))
    {ε ε' : ℤˣ} {j j' : ℤ}
    (hA : ∀ t : ℂˣ, t ^ p = 1 → eval₂ (Int.castRingHom ℂ) t Δ * ((t : ℂ) ^ a - 1) *
      ((t : ℂ) ^ (q * a) - 1) = ((ε : ℤ) : ℂ) * (t : ℂ) ^ j * ((t : ℂ) - 1) ^ 2)
    (hA' : ∀ t : ℂˣ, t ^ p = 1 → eval₂ (Int.castRingHom ℂ) t Δ' * ((t : ℂ) ^ a - 1) *
      ((t : ℂ) ^ (q * a) - 1) = ((ε' : ℤ) : ℂ) * (t : ℂ) ^ j' * ((t : ℂ) - 1) ^ 2)
    (hΓ : Casson.IsWalkerInvariant.gamma Δ = p * (dedekindSum q p + dedekindSum 1 p))
    (hΓ' : Casson.IsWalkerInvariant.gamma Δ' = p * (dedekindSum q p + dedekindSum 1 p)) :
    Δ = Δ' := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨l, m, t₀, u, hl, hnum, hden, hm, hma, hmq⟩ := exists_string_of_class hp hq ha
  have key : ∀ (D : ℤ[T;T⁻¹]) (_ : invert D = D)
      (_ : eval₂ (RingHom.id ℤ) 1 D = 1) (ε₀ : ℤˣ) (j₀ : ℤ),
      (∀ t : ℂˣ, t ^ p = 1 → eval₂ (Int.castRingHom ℂ) t D * ((t : ℂ) ^ a - 1) *
        ((t : ℂ) ^ (q * a) - 1) = ((ε₀ : ℤ) : ℂ) * (t : ℂ) ^ j₀ * ((t : ℂ) - 1) ^ 2) →
      Casson.IsWalkerInvariant.gamma D = p * (dedekindSum q p + dedekindSum 1 p) →
      ∀ i, (periodicTorsion D p i : ℚ) = latticeTorsion l p m t₀ i := by
    intro D hs h1 ε₀ j₀ hD hG
    have hsym := coeff_neg_of_invert_eq hs
    have hone := sum_coeff_eq_one_of_eval₂ h1
    exact eq_latticeTorsion_of_torsion hp hl hnum hm hma hmq hsym hone (by rw [hden]; exact hG) hD
  have hT : ∀ i, periodicTorsion Δ p i = periodicTorsion Δ' p i := fun i => by
    exact_mod_cast (key Δ hΔ.2.1 hΔ.2.2 ε j hA hΓ i).trans
      (key Δ' hΔ'.2.1 hΔ'.2.2 ε' j' hA' hΓ' i).symm
  refine eq_of_isNormalizedAlexanderPolynomial hΔ hΔ' hd hd' fun t ht _ => ?_
  rw [← sum_folded_mul_zpow Δ (c := fun i => (if (p : ℤ) ∣ i then 1 else 0) +
      periodicTorsion Δ p (i - 1) - 2 * periodicTorsion Δ p i + periodicTorsion Δ p (i + 1))
      (fun i => (periodicTorsion_second_difference (coeff_neg_of_invert_eq hΔ.2.1)
        (sum_coeff_eq_one_of_eval₂ hΔ.2.2) i).symm) ht,
    ← sum_folded_mul_zpow Δ' (c := fun i => (if (p : ℤ) ∣ i then 1 else 0) +
      periodicTorsion Δ' p (i - 1) - 2 * periodicTorsion Δ' p i + periodicTorsion Δ' p (i + 1))
      (fun i => (periodicTorsion_second_difference (coeff_neg_of_invert_eq hΔ'.2.1)
        (sum_coeff_eq_one_of_eval₂ hΔ'.2.2) i).symm) ht]
  simp only [hT]

end FloerLinks.Greene
