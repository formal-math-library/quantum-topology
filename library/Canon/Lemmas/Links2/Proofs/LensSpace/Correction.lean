/-
The greatest shifts of a linear lattice are the correction terms of a lens space.
-/
import Canon.Lemmas.FloerLinks.Greene.ShiftMaximum
import Canon.Published2.LensSpaceCorrection.Recursion

/-!
# Greatest shifts and correction terms

A string of norms at least two with numerator `p` and denominator `q` is the intersection form of a
plumbing with boundary `-L(p, q)`. The greatest shifts of the classes of its characteristic
covectors are the correction terms `d(-L(p, q), i)`, where the label `i` belongs to the class
`2 i + 1 - p - q`. The recursion of the shifts divides with negative remainders, and the recursion
of the correction terms divides with positive ones; the reversal of the orientation relates them.

## Main results

* `Published2.Links.LensSpace.maxShift_eq_lensCorrection`
-/

namespace Published2.Links.LensSpace

open Greene FloerLinks.Greene Published2.LensSpaceCorrection

/-- The correction term depends on the label modulo `p`. -/
theorem lensCorrection_eq_of_dvd {p q : ℕ} {i j : ℤ} (h : (p : ℤ) ∣ i - j) :
    lensCorrection p q i = lensCorrection p q j := by
  rw [lensCorrection, Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h),
    ← lensCorrection]

/-- The correction term of the 3-sphere is zero. -/
theorem lensCorrection_zero (p : ℕ) (i : ℤ) : lensCorrection p 0 i = 0 := by
  simp [lensCorrection]

/-- The remainder of Euclid's algorithm is coprime to the divisor. -/
theorem coprime_mod {p q : ℕ} (h : p.Coprime q) : q.Coprime (p % q) := by
  rwa [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

/-- The recursion of the correction terms holds for all labels below `p + q`. -/
theorem lensCorrection_recursion (q : ℕ) : ∀ {p : ℕ}, p.Coprime q → 0 < q → q ≤ p → ∀ {i : ℤ},
    0 ≤ i → i < p + q → lensCorrection p q i =
      (1 - (2 * i + 1 - p - q) ^ 2 / (p * q)) / 4 - lensCorrection q (p % q) i := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro p h hq hqp i h0 h1
    have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast (hq.trans_le hqp).ne'
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    have hlt : ∀ j : ℤ, 0 ≤ j → j < p → lensCorrection p q j =
        (1 - (2 * j + 1 - p - q) ^ 2 / (p * q)) / 4 - lensCorrection q (p % q) j := by
      intro j hj hj'
      rw [lensCorrection, if_pos hq, Int.emod_eq_of_lt hj hj']
      field_simp
    rcases lt_or_ge i p with hi | hi
    · exact hlt i h0 hi
    obtain ⟨m, rfl⟩ : ∃ m, i = m + p := ⟨i - p, by ring⟩
    have hc := coprime_mod h
    have hdvd : (q : ℤ) ∣ p - (p % q : ℕ) := by
      rw [Int.natCast_mod]; exact Int.dvd_self_sub_emod
    have hrq := Nat.mod_lt p hq
    rw [lensCorrection_eq_of_dvd (j := m) ⟨1, by ring⟩, hlt m (by omega) (by omega)]
    generalize p % q = r at *
    have hr : lensCorrection q r (m + p) = lensCorrection q r m - (2 * m + 1 - q) / q := by
      rw [lensCorrection_eq_of_dvd (j := m + r) (by simpa using hdvd)]
      rcases r.eq_zero_or_pos with rfl | h'
      · obtain rfl : q = 1 := by simpa using hc
        obtain rfl : m = 0 := by push_cast at h1; omega
        simp
      · have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast h'.ne'
        rw [ih r hrq hc h' hrq.le (by omega) (by omega),
          ih r hrq hc h' hrq.le (by omega) (by omega),
          lensCorrection_eq_of_dvd (i := m + r) (j := m) ⟨1, by ring⟩]
        push_cast
        field_simp
        ring
    rw [hr]
    push_cast
    field_simp
    ring

/-- The reversal of the orientation for a small second number. -/
theorem lensCorrection_sub_of_le {p q : ℕ} (h : p.Coprime q) (hq : 0 < q) (hqp : 2 * q ≤ p)
    (i : ℤ) : lensCorrection p (p - q) i = -lensCorrection p q (i + q) := by
  have hd := Int.dvd_self_sub_emod (x := i) (m := p)
  have h0 := Int.emod_nonneg i (b := p) (by omega)
  have h1 := Int.emod_lt_of_pos i (b := p) (by omega)
  rw [lensCorrection_eq_of_dvd hd, lensCorrection_eq_of_dvd (i := i + q) (j := i % p + q)
    (by rwa [add_sub_add_right_eq_sub])]
  generalize i % (p : ℤ) = j at *
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hqp
  have hc : (s + q).Coprime q := by
    rw [two_mul, ← add_assoc] at h
    simpa using h
  have hc' : (s + 2 * q).Coprime (s + q) := by
    rw [two_mul, ← add_assoc]
    simpa using hc.symm
  rw [show s + 2 * q - q = s + q by omega,
    lensCorrection_recursion q h hq (by omega) (by omega) (by omega),
    lensCorrection_recursion (s + q) hc' (by omega) (by omega) h0 (by omega)]
  rcases s.eq_zero_or_pos with rfl | hs
  · obtain rfl : q = 1 := by simpa using hc
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals norm_num [lensCorrection_zero]
  · have hp' : (s + 2 * q : ℚ) ≠ 0 := by positivity
    have hq' : (q : ℚ) ≠ 0 := by positivity
    have hs' : (s + q : ℚ) ≠ 0 := by positivity
    have e : (s + 2 * q) % (s + q) = q := by
      rw [two_mul, ← add_assoc, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [e, lensCorrection_recursion q hc hq (by omega) h0 (by push_cast at h1 ⊢; omega),
      Nat.add_mul_mod_self_right, Nat.add_mod_right,
      lensCorrection_eq_of_dvd (i := j + q) (j := j) ⟨1, by ring⟩]
    push_cast
    field_simp
    ring

/-- **The reversal of the orientation**: `L(p, p - q)` is `L(p, q)` with the opposite
orientation. -/
theorem lensCorrection_sub {p q : ℕ} (h : p.Coprime q) (hq : 0 < q) (hqp : q < p) (i : ℤ) :
    lensCorrection p (p - q) i = -lensCorrection p q (i + q) := by
  rcases le_total (2 * q) p with h' | h'
  · exact lensCorrection_sub_of_le h hq h' i
  · have := lensCorrection_sub_of_le (p := p) (q := p - q)
      ((Nat.coprime_self_sub_right hqp.le).2 h) (by omega) (by omega) (i + q)
    rw [Nat.sub_sub_self hqp.le] at this
    rw [this, neg_neg]
    exact lensCorrection_eq_of_dvd ⟨-1, by push_cast [hqp.le]; ring⟩

/-- **The greatest shifts are correction terms of lens spaces.** -/
theorem maxShift_eq_lensCorrection : ∀ {l : List ℤ}, (∀ a ∈ l, 2 ≤ a) → ∀ i : ℤ,
    maxShift l (2 * i + 1 - num l - den l) = lensCorrection (num l).toNat (den l).toNat i
  | [], _, i => by simp [maxShift, lensCorrection_zero]
  | a :: l, hl, i => by
    have hl' : ∀ x ∈ l, 2 ≤ x := fun x hx => hl x (List.mem_cons_of_mem a hx)
    have hp := num_pos _ hl
    have hq := num_pos l hl'
    obtain ⟨hr, hrq⟩ := den_nonneg_and_lt_num l hl'
    have hqp : num l < num (a :: l) := den_cons a l ▸ (den_nonneg_and_lt_num _ hl).2
    have hc := isCoprime_num_den (a :: l)
    have hc' := isCoprime_num_den l
    have ih := maxShift_eq_lensCorrection hl'
    have h0 := Int.emod_nonneg i hp.ne'
    have h1 := Int.emod_lt_of_pos i hp
    have hd := Int.dvd_self_sub_emod (x := i) (m := num (a :: l))
    rw [lensCorrection_eq_of_dvd (j := i % num (a :: l)) (by rwa [Int.toNat_of_nonneg hp.le]),
      maxShift_congr (N' := 2 * (i % num (a :: l)) + 1 - num (a :: l) - den (a :: l)) (by
        obtain ⟨c, hc⟩ := hd
        exact ⟨c, by linear_combination 2 * hc⟩)]
    generalize i % num (a :: l) = j at *
    rw [maxShift_cons hl ⟨j + 1, by ring⟩ (by rw [den_cons, abs_lt]; omega), firstSquareShift,
      show 2 * j + 1 - num (a :: l) - den (a :: l) + a * num l =
        2 * (j + den l) + 1 - num l - den l by rw [num_cons, den_cons]; ring, ih]
    have hpr := num_cons a l
    rw [den_cons] at hc ⊢
    generalize num (a :: l) = P at *
    generalize num l = Q at *
    generalize den l = R at *
    obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hp.le
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hq.le
    obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hr
    rw [Nat.isCoprime_iff_coprime] at hc hc'
    simp only [Int.toNat_natCast]
    have key : lensCorrection q r (j + r) = -lensCorrection q (p % q) j := by
      rcases r.eq_zero_or_pos with rfl | h
      · obtain rfl : q = 1 := by simpa using hc'
        simp [lensCorrection_zero, Nat.mod_one]
      · have e : p % q = q - r := by
          zify [(by omega : r ≤ q)]
          rw [hpr, show a * q - r = (q - r : ℤ) + q * (a - 1) by ring, Int.add_mul_emod_self_left,
            Int.emod_eq_of_lt (by omega) (by omega)]
        rw [e, lensCorrection_sub hc' h (by omega), neg_neg]
    rw [key, lensCorrection_recursion q hc (by omega) (by omega) h0 (by omega)]
    push_cast
    ring

end Published2.Links.LensSpace
