/-
Divisibility by `1 - ζ` of an element whose square is divisible by it.
-/
import Canon.Lemmas.WRT.IntegralRing

/-!
# Squares divisible by `h = 1 - A²`

Modulo `h` the generators of `O_p` are fixed by the Frobenius map, so every element is, and an
element whose square is a multiple of `h` is one itself.

## Main results

* `WRT.exists_eq_one_sub_mul_of_mul_self`.
-/

namespace WRT

variable {p : ℕ} [hp : Fact p.Prime] {A : ℂˣ}

/-- An element of `O_p` whose square is a multiple of `1 - A²` is a multiple of it. -/
theorem exists_eq_one_sub_mul_of_mul_self (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {x y : ℂ}
    (hx : x ∈ integralRing p A) (hy : y ∈ integralRing p A)
    (h : x * x = (1 - (A : ℂ) ^ 2) * y) :
    ∃ z ∈ integralRing p A, x = (1 - (A : ℂ) ^ 2) * z := by
  set O := integralRing p A
  set q : O := ⟨(A : ℂ) ^ 2, sq_mem_integralRing hA⟩ with hqd
  have hq : IsPrimitiveRoot q p :=
    IsPrimitiveRoot.of_map_of_injective (f := O.subtype)
      (hA.pow (by have := hp.out.pos; omega) rfl) Subtype.val_injective
  have hpI : 1 - q ∣ (p : O) :=
    (dvd_pow_self _ (by have := hp.out.two_le; omega)).trans
      (KirbyColour.associated_natCast_one_sub_pow hp.out hq).dvd
  have hfrob : ∀ z (hz : z ∈ O), 1 - q ∣ (⟨z, hz⟩ : O) ^ p - ⟨z, hz⟩ := fun z hz => by
    induction hz using Subring.closure_induction with
    | mem z hz =>
      have hgen : z = (A : ℂ) ^ 2 ∨ p % 4 = 1 ∧ z = Complex.I :=
        hz.imp And.left And.symm
      obtain rfl | ⟨h4, rfl⟩ := hgen
      · change 1 - q ∣ q ^ p - q
        rw [hq.pow_eq_one]
      · refine ⟨0, ?_⟩
        rw [mul_zero, sub_eq_zero]
        refine Subtype.ext ?_
        change Complex.I ^ p = Complex.I
        rw [← Nat.div_add_mod p 4, h4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul,
          pow_one]
    | zero =>
      change 1 - q ∣ (0 : O) ^ p - 0
      rw [zero_pow hp.out.ne_zero, sub_zero]
      exact dvd_zero _
    | one =>
      change 1 - q ∣ (1 : O) ^ p - 1
      simp
    | add a b ha hb iha ihb =>
      obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out (⟨a, ha⟩ : O) ⟨b, hb⟩
      change 1 - q ∣ ((⟨a, ha⟩ : O) + ⟨b, hb⟩) ^ p - (⟨a, ha⟩ + ⟨b, hb⟩)
      rw [hr, mul_assoc, mul_assoc, show ∀ s t u v w : O, s + t + u - (v + w) =
        s - v + (t - w) + u from fun s t u v w => by ring]
      exact dvd_add (dvd_add iha ihb) (hpI.mul_right _)
    | neg a ha ih =>
      rcases hp.out.eq_two_or_odd' with rfl | hodd
      · change 1 - q ∣ (-(⟨a, ha⟩ : O)) ^ 2 - -⟨a, ha⟩
        convert dvd_add ih (hpI.mul_right (⟨a, ha⟩ : O)) using 1
        push_cast
        ring
      · change 1 - q ∣ (-(⟨a, ha⟩ : O)) ^ p - -⟨a, ha⟩
        rw [hodd.neg_pow, ← neg_sub', dvd_neg]
        exact ih
    | mul a b ha hb iha ihb =>
      change 1 - q ∣ ((⟨a, ha⟩ : O) * ⟨b, hb⟩) ^ p - ⟨a, ha⟩ * ⟨b, hb⟩
      rw [mul_pow, show ∀ s t v w : O, s * t - v * w = (s - v) * t + v * (t - w) from
        fun s t v w => by ring]
      exact dvd_add (iha.mul_right _) (ihb.mul_left _)
  obtain ⟨c, hc⟩ : 1 - q ∣ (⟨x, hx⟩ : O) := by
    refine (dvd_sub_right ?_).1 (hfrob x hx)
    rw [← Nat.sub_add_cancel hp.out.two_le, pow_add, sq]
    exact Dvd.dvd.mul_left ⟨⟨y, hy⟩, Subtype.ext (by simpa [hqd] using h)⟩ _
  exact ⟨c, c.2, by simpa [hqd] using congrArg Subtype.val hc⟩

end WRT
