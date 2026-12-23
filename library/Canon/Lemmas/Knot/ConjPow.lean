/-
Powers of complex numbers in which a negative exponent conjugates, and the Seifert links.
-/
import Canon.Knot.SeifertLink

/-!
# The powers with conjugates

For proofs it is convenient to have one formula for the first set of `S(p, q | X)` in all the
cases of the signs of `p` and `q`.

* `Knot.conjPow z n`: the power `z ^ n` for `n ≥ 0` and `(conj z) ^ (-n)` for `n < 0`.
* `Knot.seifertLink_eq_conjPow`: the first set of `S(p, q | X)` is cut out by the equation
  `conjPow z₁ p = conjPow z₂ q`.
-/

namespace Knot

/-- The power of a complex number `z` with an integer exponent `n` in which a negative exponent
is read as a power of the conjugate: `z ^ n` for `n ≥ 0` and `(conj z) ^ (-n)` for `n < 0`.  For
`z` on the unit circle this is the usual power `z ^ n`. -/
def conjPow (z : ℂ) (n : ℤ) : ℂ :=
  if 0 ≤ n then z ^ n.toNat else (starRingEnd ℂ z) ^ (-n).toNat

/-- The case distinction by the sign of `p q` in the first set of `S(p, q | X)` is one equation
between powers with conjugates. -/
theorem ite_pow_eq_iff_conjPow (z w : ℂ) (p q : ℤ) :
    (if 0 ≤ p * q then z ^ p = w ^ q else z ^ p.natAbs = starRingEnd ℂ w ^ q.natAbs) ↔
      conjPow z p = conjPow w q := by
  have h1 : ∀ (u : ℂ) (n : ℕ), conjPow u n = u ^ n := fun u n => by simp [conjPow]
  have h2 : ∀ (u : ℂ) (n : ℕ), conjPow u (-(n : ℤ)) = starRingEnd ℂ u ^ n := fun u n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [conjPow]
    · rw [conjPow, if_neg (by omega), neg_neg, Int.toNat_natCast]
  have hi := (starRingEnd ℂ).injective
  by_cases h : 0 ≤ p * q
  · rw [if_pos h]
    rcases mul_nonneg_iff.1 h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · lift p to ℕ using hp
      lift q to ℕ using hq
      rw [h1, h1, zpow_natCast, zpow_natCast]
    · obtain ⟨a, rfl⟩ := Int.exists_eq_neg_ofNat hp
      obtain ⟨b, rfl⟩ := Int.exists_eq_neg_ofNat hq
      rw [h2, h2, zpow_neg, zpow_neg, inv_inj, zpow_natCast, zpow_natCast, ← map_pow, ← map_pow,
        hi.eq_iff]
  · rw [if_neg h]
    rcases mul_neg_iff.1 (not_le.1 h) with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · lift p to ℕ using hp.le
      obtain ⟨b, rfl⟩ := Int.exists_eq_neg_ofNat hq.le
      rw [h1, h2, Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    · lift q to ℕ using hq.le
      obtain ⟨a, rfl⟩ := Int.exists_eq_neg_ofNat hp.le
      rw [h1, h2, Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_natCast, ← hi.eq_iff,
        map_pow, map_pow, Complex.conj_conj]

/-- The set `S(p, q | X)` by one equation between powers with conjugates. -/
theorem seifertLink_eq_conjPow (p q : ℤ) (X : Set (Fin 2)) :
    seifertLink p q X =
      {x | conjPow ⟨x.1 0, x.1 1⟩ p = conjPow ⟨x.1 2, x.1 3⟩ q} ∪
        {x | 0 ∈ X ∧ x.1 2 = 0 ∧ x.1 3 = 0} ∪ {x | 1 ∈ X ∧ x.1 0 = 0 ∧ x.1 1 = 0} := by
  simp only [seifertLink, ite_pow_eq_iff_conjPow]

end Knot
