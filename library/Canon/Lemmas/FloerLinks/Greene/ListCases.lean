/-
The families of knots behind the pairs of the Berge list.
-/
import Canon.Lemmas.FloerLinks.Greene.Fibre.Arithmetic
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Arith.III
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Arith.IV
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Arith.TorusCable
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Arith.V
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Words

/-!
# The list, family by family

Types I to V are one bridge braids with winding `k` and slope `± p`, types VII and VIII curves on
a genus one fibre and types IX and X the two sporadic families; type VI lies in type V and types XI
and XII are IX and X with negative `k`.  So a relation between an order and a class that holds for
every member of the four kinds of families holds for every pair of the list, up to the sign and the
inverse of the class.

## Main results

* `FloerLinks.Greene.exists_class_of_isBergeParameter`: the reduction to the families.
* `FloerLinks.Greene.dvd_class_of_inverse`: the inverse of a class agreeing with `± k^{± 1}`
  agrees with `± k^{± 1}`.
-/

namespace FloerLinks.Greene

open SolidTorusBraid Fibre

/-- **The list comes from the families.**  If `R p w` holds for the slope and winding of every
braid, for the framing and linking number of every curve on a fibre of each determinant and for
both sporadic families, every pair `(p, k)` of the Berge list has some `w` agreeing with
`± k^{± 1}` modulo `p` with `R p w`. -/
theorem exists_class_of_isBergeParameter {R : ℕ → ℤ → Prop}
    (hbraid : ∀ (w : ℕ) (a : ℤ) (n p : ℕ), IsBraidData w a n → 2 ≤ p →
      (surfaceSlope w a n).natAbs = p → R p w)
    (hfibre : ∀ e : ℤ, e = 1 ∨ e = -1 → ∃ A B C D : ℤ, (B - C) ^ 2 = 1 ∧ A * D - B * C = e ∧
      ∀ (v w : ℤ × ℤ) (p : ℕ), v.1 * w.2 - v.2 * w.1 = 1 → 2 ≤ p →
        (seifertPairing A B C D v v).natAbs = p → R p (seifertPairing A B C D w v))
    (hIX : ∀ (j : ℤ) (p : ℕ), 2 ≤ p →
      (p : ℤ) = (1 + 5 * j) * (1 + 4 * j) + j * (2 * j) → R p (5 * (1 + 4 * j) + 2 * j))
    (hX : ∀ (j : ℤ) (p : ℕ), 2 ≤ p →
      (p : ℤ) = (1 + 3 * j) * (2 + 6 * j) + j * (1 + 4 * j) →
        R p (3 * (2 + 6 * j) + (1 + 4 * j)))
    {p : ℕ} {k : ℤ} (hp : 2 ≤ p) (h : _root_.Greene.IsBergeParameter p k) :
    ∃ w : ℤ, R p w ∧ ((p : ℤ) ∣ w - k ∨ (p : ℤ) ∣ w + k ∨ (p : ℤ) ∣ w * k - 1 ∨
      (p : ℤ) ∣ w * k + 1) := by
  have braid : (∃ (w : ℕ) (a : ℤ) (n : ℕ), (w : ℤ) = k ∧ IsBraidData w a n ∧
      (surfaceSlope w a n = p ∨ surfaceSlope w a n = -(p : ℤ))) →
      ∃ w : ℤ, R p w ∧ ((p : ℤ) ∣ w - k ∨ (p : ℤ) ∣ w + k ∨ (p : ℤ) ∣ w * k - 1 ∨
        (p : ℤ) ∣ w * k + 1) := by
    rintro ⟨w, a, n, hw, hdata, hs⟩
    exact ⟨w, hbraid w a n p hdata hp (by omega), .inl (by simp [hw])⟩
  have fibre : ∀ e : ℤ, e = 1 ∨ e = -1 →
      ((p : ℤ) ∣ k ^ 2 + k + e ∨ (p : ℤ) ∣ k ^ 2 - k + e) →
      ∃ w : ℤ, R p w ∧ ((p : ℤ) ∣ w - k ∨ (p : ℤ) ∣ w + k ∨ (p : ℤ) ∣ w * k - 1 ∨
        (p : ℤ) ∣ w * k + 1) := by
    intro e he hk
    obtain ⟨A, B, C, D, hBC, hdet, hR⟩ := hfibre e he
    obtain ⟨v, w, hvw, hv, hw⟩ := exists_classes_of_dvd hBC hdet he (by omega) hk
    refine ⟨_, hR v w p hvw hp (by rw [Int.abs_eq_natAbs] at hv; exact_mod_cast hv), ?_⟩
    simpa only [Int.modEq_comm.trans Int.modEq_iff_dvd, sub_neg_eq_add] using hw
  rcases h with h | h | h | h | h | h | h | h | h
  · exact braid (exists_isBraidData_of_isBergeI h)
  · exact braid (exists_isBraidData_of_isBergeII h)
  · exact braid (exists_isBraidData_of_isBergeIII h)
  · exact braid (exists_isBraidData_of_isBergeIV h)
  · exact braid (exists_isBraidData_of_isBergeV h)
  · exact fibre 1 (.inl rfl) (.inl h)
  · exact fibre (-1) (.inr rfl)
      (.inr (by simpa [_root_.Greene.IsBergeVIII, ← sub_eq_add_neg] using h))
  · obtain ⟨j, hj, hk⟩ := Sporadic.exists_sporadicIX h
    exact ⟨_, hIX j p hp hj, .inr (.inr (.inr hk))⟩
  · obtain ⟨j, hj, hk⟩ := Sporadic.exists_sporadicX h
    exact ⟨_, hX j p hp hj, .inr (.inr (.inr hk))⟩

/-- If `w` is `± k^{± 1}` modulo `p`, an inverse of `± w` is also `± k^{± 1}`. -/
theorem dvd_class_of_inverse {p k k' w : ℤ} (hk' : p ∣ k' * w - 1 ∨ p ∣ k' * w + 1)
    (hw : p ∣ w - k ∨ p ∣ w + k ∨ p ∣ w * k - 1 ∨ p ∣ w * k + 1) :
    p ∣ k' - k ∨ p ∣ k' + k ∨ p ∣ k' * k - 1 ∨ p ∣ k' * k + 1 := by
  rcases hk' with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rcases hw with ⟨r, hr⟩ | ⟨r, hr⟩ | ⟨r, hr⟩ | ⟨r, hr⟩
  · exact .inr (.inr (.inl ⟨s - k' * r, by linear_combination hs - k' * hr⟩))
  · exact .inr (.inr (.inr ⟨k' * r - s, by linear_combination k' * hr - hs⟩))
  · exact .inl ⟨k * s - k' * r, by linear_combination k * hs - k' * hr⟩
  · exact .inr (.inl ⟨k' * r - k * s, by linear_combination k' * hr - k * hs⟩)
  · exact .inr (.inr (.inr ⟨s - k' * r, by linear_combination hs - k' * hr⟩))
  · exact .inr (.inr (.inl ⟨k' * r - s, by linear_combination k' * hr - hs⟩))
  · exact .inr (.inl ⟨k * s - k' * r, by linear_combination k * hs - k' * hr⟩)
  · exact .inl ⟨k' * r - k * s, by linear_combination k' * hr - k * hs⟩

end FloerLinks.Greene
