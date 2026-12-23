/-
The defects of the three lens spaces of a pretzel knot.
-/
import Canon.Lemmas.Knot.CassonGordon.LensDefect
import Canon.Lemmas.Knot.SliceRibbon.PretzelColours
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FieldSimp

/-!
# The defects of the lens spaces of the three fibres

Refilling the fibre of order `p` of the double branched cover of a pretzel knot along the slope
`c + k h`, which a character of order `d` with `p k ≡ 1` modulo `d` kills, leaves the lens space
`L(n, k)`, `n = |p k - 1|`.  Its defect is `(S s - S 0) / n²` for the sum `S` of the products of
sawtooth values at the pairs `(i, p (s - i))`.  The sum is found by its difference
`S (s + 1) - S s`, a combination of two sawtooth values.  Three such defects with `k`'s of sum
zero, less the signature of the bordism between the branched cover and the lens spaces, leave
twice the pretzel defect plus a term smaller than `d²`.

## Main statements

* `PretzelColour.pairSum_sub_zero`: the closed form of the sum for one fibre.
* `PretzelColour.abs_defect_lt_of_lensDefects`: the bound on the pretzel defect.
* `PretzelColour.pairSum_one_sub_zero`: the closed form for `L(n, 1)`, the piece of a fibre when
  the regular fibre has value zero.
* `PretzelColour.abs_defect_lt_of_zeroLensDefects`: the bound in that case.
-/

open Finset Knot.LensDefect

namespace PretzelColour

/-- The sum of the products of the sawtooth values at the pairs `(i, p (s - i))` modulo `n`. -/
def pairSum (n : ℕ) (p s : ℤ) : ℤ :=
  ∑ i ∈ range n, sawtooth n i * sawtooth n (p * (s - i))

/-- The sawtooth depends only on the residue. -/
theorem sawtooth_congr {n x y : ℤ} (h : n ∣ x - y) : sawtooth n x = sawtooth n y := by
  unfold sawtooth
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h)]

/-- The sawtooth is odd. -/
theorem sawtooth_neg (n : ℕ) (x : ℤ) : sawtooth n (-x) = -sawtooth n x := by
  unfold sawtooth
  by_cases h : x % (n : ℤ) = 0
  · simp [h, Int.emod_eq_zero_of_dvd (Int.dvd_neg.2 (Int.dvd_of_emod_eq_zero h))]
  · have h' : ¬ (-x) % (n : ℤ) = 0 := fun e =>
      h (Int.emod_eq_zero_of_dvd (Int.dvd_neg.1 (Int.dvd_of_emod_eq_zero e)))
    rw [if_neg h, if_neg h', Int.neg_emod,
      if_neg fun e => h (Int.emod_eq_zero_of_dvd e), Int.natAbs_natCast]
    ring

/-- The step of the sawtooth: two, less the period on either side of a multiple of it. -/
theorem sawtooth_succ {n : ℤ} (hn : 2 ≤ n) (x : ℤ) :
    sawtooth n (x + 1) - sawtooth n x =
      2 - n * ((if x % n = 0 then 1 else 0) + (if (x + 1) % n = 0 then 1 else 0)) := by
  have h0 := Int.emod_nonneg x (show n ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos x (show 0 < n by omega)
  unfold sawtooth
  by_cases hl : x % n = n - 1
  · have e : (x + 1) % n = 0 := by
      rw [Int.add_emod, hl, Int.emod_eq_of_lt (show (0 : ℤ) ≤ 1 by omega) (by omega),
        sub_add_cancel, Int.emod_self]
    rw [e, hl]
    simp only [↓reduceIte, show ¬ n - 1 = 0 by omega]
    ring
  · have e : (x + 1) % n = x % n + 1 := by
      rw [Int.add_emod, Int.emod_eq_of_lt (show (0 : ℤ) ≤ 1 by omega) (by omega),
        Int.emod_eq_of_lt (by omega) (by omega)]
    rw [e, if_neg (show ¬ x % n + 1 = 0 by omega), if_neg (show ¬ x % n + 1 = 0 by omega)]
    split_ifs with h <;> [rw [h]; skip] <;> ring

variable {n : ℕ}

/-- The sawtooth values at the multiples of a number sum to zero over a period. -/
theorem sum_sawtooth_mul [NeZero n] (p : ℤ) :
    ∑ t : ZMod n, sawtooth n (p * t.val) = 0 := by
  have h : ∑ t : ZMod n, sawtooth n (p * t.val) = -∑ t : ZMod n, sawtooth n (p * t.val) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.neg (ZMod n)) fun t : ZMod n => sawtooth n (p * t.val)]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← sawtooth_neg, ← mul_neg]
    refine sawtooth_congr ?_
    rw [← mul_sub]
    refine dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_) _
    simp
  omega

/-- The sum read over the residues, with the roles of the two factors exchanged. -/
theorem pairSum_eq_univ [NeZero n] (p s : ℤ) :
    pairSum n p s = ∑ t : ZMod n, sawtooth n (s - t.val) * sawtooth n (p * t.val) := by
  have h : pairSum n p s =
      ∑ i : ZMod n, sawtooth n i.val * sawtooth n (p * (s - i.val)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    exact (Fin.sum_univ_eq_sum_range
      (fun i => sawtooth ((m + 1 : ℕ) : ℤ) i * sawtooth ((m + 1 : ℕ) : ℤ) (p * (s - i))) _).symm
  rw [h, ← Equiv.sum_comp (Equiv.subLeft (s : ZMod n))]
  refine sum_congr rfl fun t _ => ?_
  congr 1
  · refine sawtooth_congr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_)
    simp
  · refine sawtooth_congr ?_
    rw [← mul_sub]
    refine dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_) _
    simp

/-- **The difference of the sum.** -/
theorem pairSum_succ_sub (hn : 2 ≤ n) (p s : ℤ) :
    pairSum n p (s + 1) - pairSum n p s =
      -(n : ℤ) * (sawtooth n (p * s) + sawtooth n (p * (s + 1))) := by
  have : NeZero n := ⟨by omega⟩
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hat : ∀ e : ℤ, ∑ t : ZMod n,
      (if (e - (t.val : ℤ)) % n = 0 then sawtooth n (p * t.val) else 0) = sawtooth n (p * e) := by
    intro e
    rw [sum_eq_single (e : ZMod n)]
    · rw [if_pos (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simp)))]
      refine sawtooth_congr ?_
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simp)) _
    · intro t _ ht
      refine if_neg fun h => ht ?_
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 (Int.dvd_of_emod_eq_zero h)
      push_cast at this
      rw [ZMod.natCast_zmod_val] at this
      exact (sub_eq_zero.1 this).symm
    · exact fun h => absurd (mem_univ _) h
  rw [pairSum_eq_univ, pairSum_eq_univ, ← sum_sub_distrib]
  calc _ = ∑ t : ZMod n, (2 * sawtooth n (p * t.val) -
        n * ((if (s - (t.val : ℤ)) % n = 0 then sawtooth n (p * t.val) else 0) +
          (if (s + 1 - (t.val : ℤ)) % n = 0 then sawtooth n (p * t.val) else 0))) := by
        refine sum_congr rfl fun t _ => ?_
        rw [← sub_mul, show s + 1 - (t.val : ℤ) = s - t.val + 1 by ring, sawtooth_succ hn']
        split_ifs <;> ring
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, sum_sawtooth_mul, ← mul_sum, sum_add_distrib, hat, hat]
      ring

/-- The sum changes sign with the multiplier. -/
theorem pairSum_neg (p s : ℤ) : pairSum n (-p) s = -pairSum n p s := by
  rw [pairSum, pairSum, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [neg_mul, sawtooth_neg, mul_neg]

/-- The quadratic expression of the closed form, at `s` with `w` the residue of `p s`. -/
def legForm (n p k s w : ℤ) : ℤ :=
  2 * p * s * (n - s) + 2 * k * w * (n - w) - 2 * n * s - 2 * n * w + 4 * s * w

/-- **The closed form for a positive multiplier.** -/
theorem pairSum_sub_zero {p k ε : ℤ} (hn : 2 ≤ n) (hp : 0 < p) (hε : ε = 1 ∨ ε = -1)
    (hpk : p * k = 1 + ε * n) {s : ℤ} (hs : 0 < s) (hsn : s < n) :
    pairSum n p s - pairSum n p 0 = ε * legForm n p k s (p * s % n) - (n : ℤ) ^ 2 := by
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℤ) ≠ 0 := by omega
  -- the residue `w` of `p s` satisfies `s ≡ k w` and does not vanish
  have hcong : ∀ t : ℤ, (n : ℤ) ∣ t - k * (p * t % n) := fun t =>
    ⟨k * (p * t / n) - ε * t, by
      rw [Int.emod_def]; linear_combination (-t) * hpk⟩
  have hw : ∀ t : ℤ, 0 < t → t < n → 0 < p * t % n ∧ p * t % n < n := fun t ht0 htn => by
    refine ⟨lt_of_le_of_ne (Int.emod_nonneg _ hn0) fun e => ?_, Int.emod_lt_of_pos _ (by omega)⟩
    have := hcong t
    rw [← e, mul_zero, sub_zero] at this
    exact absurd (Int.le_of_dvd ht0 this) (by omega)
  have hsaw : ∀ t : ℤ, 0 < t → t < n → sawtooth n (p * t) = 2 * (p * t % n) - n := fun t h0 h1 => by
    rw [sawtooth, if_neg (hw t h0 h1).1.ne']
  have hK : (ε = 1 ∧ 0 < k) ∨ (ε = -1 ∧ k < 0) := by
    rcases hε with rfl | rfl
    · exact Or.inl ⟨rfl, pos_of_mul_pos_right (by rw [hpk]; omega) hp.le⟩
    · refine Or.inr ⟨rfl, ?_⟩
      by_contra hk
      nlinarith [mul_nonneg hp.le (not_lt.1 hk)]
  induction s, (show (1 : ℤ) ≤ s from hs) using Int.leInduction with
  | base =>
    have h := pairSum_succ_sub hn p 0
    rw [zero_add, mul_zero, show sawtooth (n : ℤ) 0 = 0 by simp [sawtooth]] at h
    rw [h, mul_one, legForm]
    have hw1 := hw 1 one_pos (by omega)
    rw [mul_one] at hw1
    have hp1 := hsaw 1 one_pos (by omega)
    rw [mul_one] at hp1
    rw [hp1]
    rcases lt_trichotomy p n with hlt | rfl | hgt
    · rw [Int.emod_eq_of_lt hp.le hlt]
      rcases hε with rfl | rfl
      · linear_combination (-2) * ((n : ℤ) - p) * hpk
      · linear_combination 2 * ((n : ℤ) - p) * hpk
    · simp at hw1
    · rcases hK with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
      · obtain rfl : k = 1 := by nlinarith
        obtain rfl : p = n + 1 := by linarith
        rw [Int.add_emod_left, Int.emod_eq_of_lt zero_le_one (by omega)]
        ring
      · nlinarith
  | succ s hs1 ih =>
    have hs0 : 0 < s := by omega
    have hsn' : s < n := by omega
    have ih' := ih hs0 hsn'
    have hd := pairSum_succ_sub hn p s
    rw [hsaw s hs0 hsn', hsaw (s + 1) (by omega) hsn] at hd
    obtain ⟨hw0, hw1⟩ := hw s hs0 hsn'
    obtain ⟨hw0', hw1'⟩ := hw (s + 1) (by omega) hsn
    obtain ⟨i, hi⟩ := hcong s
    set w := p * s % n with hwdef
    set w' := p * (s + 1) % n
    obtain ⟨j, hj⟩ : (n : ℤ) ∣ w + p - w' :=
      ⟨p * (s + 1) / n - p * s / n, by rw [hwdef]; simp only [w', Int.emod_def]; ring⟩
    -- the jump is one at most, and at a jump `s` is read off `w`
    have hR : j * (-1 - k * ((n : ℤ) - 2 * w - p + n * j) + n - 2 * s) = 0 := by
      have hj0 : 0 ≤ j := by nlinarith
      have hpn : p ≤ n + 1 := by
        rcases hK with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ <;> nlinarith
      have hj2 : j < 2 := by
        by_contra hcon
        have hp' : p = n + 1 := by nlinarith
        have hk1 : k = 1 := by
          rcases hK with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ <;> nlinarith
        subst hp' hk1
        have : w = s := by
          rw [hwdef, show ((n : ℤ) + 1) * s = s + n * s by ring, Int.add_mul_emod_self_left,
            Int.emod_eq_of_lt (by omega) hsn']
        nlinarith
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · ring
      · rw [mul_one] at hj
        rcases hK with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
        · have hlo : 0 < k * ((n : ℤ) - w) := mul_pos hk (by omega)
          have hhi : k * ((n : ℤ) - w) ≤ n + 1 - k := by
            have := mul_le_mul_of_nonneg_left (show (n : ℤ) - w ≤ p - 1 by omega) hk.le
            linarith
          have e : s + k * ((n : ℤ) - w) - n = n * (i + k - 1) := by linear_combination hi
          obtain hi0 : i + k - 1 = 0 := by nlinarith
          rw [hi0, mul_zero] at e
          linear_combination hpk - 2 * e
        · have hlo : k * ((n : ℤ) - w) < 0 := mul_neg_of_neg_of_pos hk (by omega)
          have hhi : -(n : ℤ) < k * ((n : ℤ) - w) := by
            have := mul_le_mul_of_nonpos_left (show (n : ℤ) - w ≤ p - 1 by omega) hk.le
            linarith
          have e : s + k * ((n : ℤ) - w) = n * (i + k) := by linear_combination hi
          obtain hi0 : i + k = 0 := by nlinarith
          rw [hi0, mul_zero] at e
          linear_combination hpk - 2 * e
    have hstep : ε * (legForm n p k (s + 1) w' - legForm n p k s w) =
        2 * (n : ℤ) * (n - w - w') := by
      have hw' : w' = w + p - n * j := by linarith
      rw [hw', legForm, legForm]
      rcases hε with rfl | rfl
      · linear_combination (2 * ((n : ℤ) - 2 * w - p + n * j)) * hpk + 2 * (n : ℤ) * hR
      · linear_combination (-2 * ((n : ℤ) - 2 * w - p + n * j)) * hpk - 2 * (n : ℤ) * hR
    linear_combination hd + ih' - hstep

/-- The quadratic of one fibre at the residue `x` of order `d`, scaled by `d²`. -/
def legDefect (p k : ℤ) (d : ℕ) (x : ℤ) : ℤ :=
  -2 * p * (x * (d - x)) - 2 * k * residueProd d (p * x) + 2 * d * x + 2 * d * (p * x % d) -
    4 * x * (p * x % d) - (1 - p.sign) * (d : ℤ) ^ 2

/-- **The defect of one fibre.**  With `N = p k - 1`, `|N| = d e` and `s = x e`, the lens defect
with the sign of `N` and the signature of the fibre's summand give `legDefect`. -/
theorem lensDefect_eq {p k x : ℤ} {d e n : ℕ} (hd : 2 ≤ d) (hn : n = (p * k - 1).natAbs)
    (hde : n = d * e) (he : 0 < e) (hx : 0 < x) (hxd : x < d) :
    -(p * k - 1).sign * (pairSum n p (x * e) - pairSum n p 0) -
        (p * (p * k - 1)).sign * (n : ℤ) ^ 2 = (e : ℤ) ^ 2 * legDefect p k d x := by
  have hn2 : 2 ≤ n := by rw [hde]; nlinarith
  have he' : (0 : ℤ) < e := by exact_mod_cast he
  have hden : (n : ℤ) = (d : ℤ) * e := by exact_mod_cast hde
  have hs : 0 < x * (e : ℤ) := mul_pos hx he'
  have hsn : x * (e : ℤ) < n := by rw [hden]; exact mul_lt_mul_of_pos_right hxd he'
  have hsgn : p * k - 1 = (p * k - 1).sign * n := by
    rw [hn]; exact (Int.sign_mul_natAbs _).symm
  have hN : p * k - 1 ≠ 0 := fun h => by simp [h] at hn; omega
  have hε : (p * k - 1).sign = 1 ∨ (p * k - 1).sign = -1 := by
    rcases lt_or_gt_of_ne hN with h | h
    · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
    · exact Or.inl (Int.sign_eq_one_of_pos h)
  rw [Int.sign_mul]
  generalize (p * k - 1).sign = ε at hsgn hε ⊢
  have hres : ∀ y : ℤ, y * (x * e) % n = (y * x % d) * e := fun y => by
    rw [hden, ← mul_assoc, mul_comm (y * x) (e : ℤ), mul_comm (d : ℤ) (e : ℤ),
      Int.mul_emod_mul_of_pos _ _ he', mul_comm]
  have hhne : ∀ y : ℤ, y * k = 1 + ε * n → y * x % (d : ℤ) ≠ 0 := fun y hy h0 => by
    obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h0
    have : (d : ℤ) ∣ x := ⟨k * c - ε * e * x, by linear_combination k * hc - x * hy - x * ε * hden⟩
    exact absurd (Int.le_of_dvd hx this) (by omega)
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · have hpk : -p * -k = 1 + ε * n := by linear_combination hsgn
    have h := pairSum_sub_zero hn2 (neg_pos.2 hp) hε hpk hs hsn
    rw [pairSum_neg, pairSum_neg, hres] at h
    have hm : -p * x % (d : ℤ) = d - p * x % d := by
      rw [neg_mul, Int.neg_emod, if_neg fun h0 => hhne p (by linear_combination hsgn)
        (Int.emod_eq_zero_of_dvd h0), Int.natAbs_natCast]
    rw [hm, legForm, hden] at h
    rw [Int.sign_eq_neg_one_of_neg hp, legDefect, Int.sign_eq_neg_one_of_neg hp, residueProd, hden]
    rcases hε with rfl | rfl
    · linear_combination h
    · linear_combination -h
  · exfalso
    simp at hsgn
    rcases hε with rfl | rfl <;> omega
  · have h := pairSum_sub_zero (k := k) hn2 hp hε (by linear_combination hsgn) hs hsn
    rw [hres, legForm, hden] at h
    rw [Int.sign_eq_one_of_pos hp, legDefect, Int.sign_eq_one_of_pos hp, residueProd, hden]
    rcases hε with rfl | rfl
    · linear_combination -h
    · linear_combination h

/-- **The three fibres.**  For residues `a`, `b`, `c` with the same value on the regular fibre and
`a + b ≡ c`, and `k`'s of sum zero, the three defects less one are twice the pretzel defect plus or
minus `d (2 h - d)`. -/
theorem sum_legDefect {p q r k₁ k₂ k₃ a b c : ℤ} {d : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hk : k₁ + k₂ + k₃ = 0) (ha : 0 < a ∧ a < d) (hb : 0 < b ∧ b < d) (hc : 0 < c ∧ c < d)
    (hsum : (d : ℤ) ∣ a + b - c) (hqb : (d : ℤ) ∣ p * a - q * b) (hrc : (d : ℤ) ∣ p * a - r * c)
    (hh : ¬ (d : ℤ) ∣ p * a) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ legDefect p k₁ d a + legDefect q k₂ d b + legDefect (-r) k₃ d c -
      (d : ℤ) ^ 2 = 2 * defect p q r d a b 1 + σ * (d * (2 * (p * a % d) - d)) := by
  have hd : (0 : ℤ) < d := by omega
  set h := p * a % (d : ℤ) with hdef
  have eb : q * b % (d : ℤ) = h :=
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd
      ((dvd_neg.2 hqb).trans (dvd_of_eq (by ring)))))
  have ec : r * c % (d : ℤ) = h :=
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd
      ((dvd_neg.2 hrc).trans (dvd_of_eq (by ring)))))
  have h0 : h ≠ 0 := fun e => hh (Int.dvd_of_emod_eq_zero e)
  have ec' : -r * c % (d : ℤ) = d - h := by
    rw [neg_mul, Int.neg_emod, ec, if_neg fun e => h0 (ec ▸ Int.emod_eq_zero_of_dvd e),
      Int.natAbs_natCast]
  have eC : (a + b) % (d : ℤ) = c := by
    rw [← Int.emod_eq_of_lt hc.1.le hc.2]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (by simpa using hsum))
  obtain ⟨t, ht⟩ := hsum
  have ht01 : t = 0 ∨ t = 1 := by
    have : -1 < t := by nlinarith
    have : t < 2 := by nlinarith
    omega
  simp only [legDefect, defect, residueProd, one_mul, eC, Int.emod_eq_of_lt ha.1.le ha.2,
    Int.emod_eq_of_lt hb.1.le hb.2, eb, ← hdef, ec', Int.sign_eq_one_of_pos hp,
    Int.sign_eq_one_of_pos hq, Int.sign_eq_neg_one_of_neg (neg_lt_zero.2 hr)]
  obtain rfl | rfl := ht01
  · exact ⟨1, Or.inl rfl, by
      linear_combination (-2 * h * ((d : ℤ) - h)) * hk + (2 * (d : ℤ) - 4 * h) * ht⟩
  · exact ⟨-1, Or.inr rfl, by
      linear_combination (-2 * h * ((d : ℤ) - h)) * hk + (2 * (d : ℤ) - 4 * h) * ht⟩

/-- The lens defect of one fibre less the signature of its summand of the bordism, as a rational
number, for `n = |p k - 1|` and the residue `x` of order `d`. -/
def fibreTerm (p k : ℤ) (d : ℕ) (x : ℤ) : ℚ :=
  -((p * k - 1).sign : ℚ) *
      ((pairSum (p * k - 1).natAbs p (x * (((p * k - 1).natAbs / d : ℕ) : ℤ)) -
        pairSum (p * k - 1).natAbs p 0 : ℤ) : ℚ) / ((p * k - 1).natAbs : ℚ) ^ 2 -
    ((p * (p * k - 1)).sign : ℚ)

/-- The term of one fibre is `legDefect` over `d²`. -/
theorem fibreTerm_eq {p k x : ℤ} {d : ℕ} (hd : 2 ≤ d) (hk : (d : ℤ) ∣ p * k - 1)
    (hne : p * k - 1 ≠ 0) (hx : 0 < x) (hxd : x < d) :
    fibreTerm p k d x = (legDefect p k d x : ℚ) / (d : ℚ) ^ 2 := by
  obtain ⟨e, he⟩ := Int.natCast_dvd.1 hk
  have he0 : 0 < e :=
    Nat.pos_of_ne_zero fun h => hne (Int.natAbs_eq_zero.1 (by rw [he, h, mul_zero]))
  have h := lensDefect_eq (p := p) (k := k) hd rfl he he0 hx hxd
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he0.ne'
  rw [fibreTerm, he, Nat.mul_div_cancel_left e (by omega)]
  rw [he] at h
  have h' := congrArg (Int.cast : ℤ → ℚ) h
  push_cast at h' ⊢
  field_simp
  linear_combination h'

/-- **The bound on the pretzel defect.**  If the three fibre terms less one, the signature of the
plane of the bordism, are at most one in absolute value then `|N| < d²`. -/
theorem abs_defect_lt_of_lensDefects {p q r k₁ k₂ k₃ a b c : ℤ} {d : ℕ} (hd : 2 ≤ d) (hp : 0 < p)
    (hq : 0 < q) (hr : 0 < r) (hk : k₁ + k₂ + k₃ = 0) (hk₁ : (d : ℤ) ∣ p * k₁ - 1)
    (hk₂ : (d : ℤ) ∣ q * k₂ - 1) (hk₃ : (d : ℤ) ∣ -r * k₃ - 1) (hne₁ : p * k₁ - 1 ≠ 0)
    (hne₂ : q * k₂ - 1 ≠ 0) (hne₃ : -r * k₃ - 1 ≠ 0) (ha : 0 < a ∧ a < d) (hb : 0 < b ∧ b < d)
    (hc : 0 < c ∧ c < d) (hsum : (d : ℤ) ∣ a + b - c) (hqb : (d : ℤ) ∣ p * a - q * b)
    (hrc : (d : ℤ) ∣ p * a - r * c) (hh : ¬ (d : ℤ) ∣ p * a)
    (hle : |fibreTerm p k₁ d a + fibreTerm q k₂ d b + fibreTerm (-r) k₃ d c - 1| ≤ 1) :
    |defect p q r d a b 1| < (d : ℤ) ^ 2 := by
  have hd0 : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [fibreTerm_eq hd hk₁ hne₁ ha.1 ha.2, fibreTerm_eq hd hk₂ hne₂ hb.1 hb.2,
    fibreTerm_eq hd hk₃ hne₃ hc.1 hc.2, ← add_div, ← add_div, div_sub' (pow_ne_zero 2 hd0.ne'),
    abs_le, le_div_iff₀ (pow_pos hd0 2), div_le_iff₀ (pow_pos hd0 2), one_mul, mul_one] at hle
  obtain ⟨σ, hσ, hs⟩ := sum_legDefect hp hq hr hk ha hb hc hsum hqb hrc hh
  have hle' : |legDefect p k₁ d a + legDefect q k₂ d b + legDefect (-r) k₃ d c - (d : ℤ) ^ 2| ≤
      (d : ℤ) ^ 2 := by
    rw [abs_le]
    obtain ⟨hlo, hhi⟩ := hle
    rw [neg_one_mul] at hlo
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  rw [hs, abs_le] at hle'
  have h0 : 0 < p * a % (d : ℤ) := lt_of_le_of_ne (Int.emod_nonneg _ (by omega))
    fun e => hh (Int.dvd_of_emod_eq_zero e.symm)
  have h1 : p * a % (d : ℤ) < d := Int.emod_lt_of_pos _ (by omega)
  have hb1 : -((d : ℤ) ^ 2) < (d : ℤ) * (2 * (p * a % d) - d) := by nlinarith
  have hb2 : (d : ℤ) * (2 * (p * a % d) - d) < (d : ℤ) ^ 2 := by nlinarith
  rw [abs_lt]
  rcases hσ with rfl | rfl <;> constructor <;> linarith

/-- **The closed form for `L(n, 1)`**, the piece of a fibre of order `n` when the regular fibre has
value zero. -/
theorem pairSum_one_sub_zero {n : ℕ} (hn : 2 ≤ n) {s : ℤ} (hs : 0 < s) (hsn : s < n) :
    pairSum n 1 s - pairSum n 1 0 = 2 * n * (s * (n - s)) - (n : ℤ) ^ 2 := by
  rw [pairSum_sub_zero (k := 1 + n) (ε := 1) hn one_pos (Or.inl rfl) (by ring) hs hsn, one_mul s,
    Int.emod_eq_of_lt hs.le hsn, legForm]
  ring

/-- The piece of a fibre of order `n` when the regular fibre has value zero: the lens defect of
`L(n, 1)` plus one, or zero when the colour vanishes. -/
def zeroFibreTerm (n d : ℕ) (x : ℤ) : ℚ :=
  if x % d = 0 then 0 else
    ((pairSum n 1 (x % d * ((n / d : ℕ) : ℤ)) - pairSum n 1 0 : ℤ) : ℚ) / (n : ℚ) ^ 2 + 1

/-- The piece is twice the order times the product of the colour and its complement, over `d²`. -/
theorem zeroFibreTerm_eq {n d : ℕ} (hd : 2 ≤ d) (hn : 0 < n) {x : ℤ}
    (hdn : x % d ≠ 0 → d ∣ n) :
    zeroFibreTerm n d x = ((2 * n * residueProd d x : ℤ) : ℚ) / (d : ℚ) ^ 2 := by
  rw [zeroFibreTerm]
  split_ifs with h
  · simp [residueProd, h]
  obtain ⟨e, rfl⟩ := hdn h
  have he : 0 < e := Nat.pos_of_mul_pos_left hn
  have h0 : 0 < x % (d : ℤ) := lt_of_le_of_ne (Int.emod_nonneg _ (by omega)) (Ne.symm h)
  have h1 : x % (d : ℤ) < d := Int.emod_lt_of_pos _ (by omega)
  have he' : (0 : ℤ) < e := by exact_mod_cast he
  rw [Nat.mul_div_cancel_left e (by omega), pairSum_one_sub_zero (by nlinarith) (mul_pos h0 he')
    (by push_cast; exact mul_lt_mul_of_pos_right h1 he'), residueProd]
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have he0 : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  push_cast
  field_simp
  ring

/-- At an odd order the product is even. -/
theorem even_residueProd {d : ℕ} (hd : Odd d) (x : ℤ) : Even (residueProd d x) := by
  rcases Int.even_or_odd (x % d) with h | h
  · exact h.mul_right _
  · exact ((Int.odd_coe_nat d).2 hd |>.sub_odd h).mul_left _

/-- **The bound when the regular fibre has value zero.** -/
theorem abs_defect_lt_of_zeroLensDefects {p q r d : ℕ} {a b : ℤ} (hd : 2 ≤ d) (hdo : Odd d)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (ha : a % d ≠ 0 → d ∣ p) (hb : b % d ≠ 0 → d ∣ q)
    (hc : (a + b) % d ≠ 0 → d ∣ r)
    (hle : |zeroFibreTerm r d (a + b) - zeroFibreTerm p d a - zeroFibreTerm q d b| ≤ 2) :
    |defect p q r d a b 1| < (d : ℤ) ^ 2 := by
  have hd0 : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [zeroFibreTerm_eq hd hr hc, zeroFibreTerm_eq hd hp ha,
    zeroFibreTerm_eq hd hq hb, ← sub_div, ← sub_div, abs_le, le_div_iff₀ (pow_pos hd0 2),
    div_le_iff₀ (pow_pos hd0 2)] at hle
  obtain ⟨hlo, hhi⟩ := hle
  have hlo' : -2 * (d : ℤ) ^ 2 ≤ 2 * r * residueProd d (a + b) - 2 * p * residueProd d a -
      2 * q * residueProd d b := by exact_mod_cast hlo
  have hhi' : 2 * r * residueProd d (a + b) - 2 * p * residueProd d a -
      2 * q * residueProd d b ≤ 2 * (d : ℤ) ^ 2 := by exact_mod_cast hhi
  have hN : Even (defect p q r d a b 1) :=
    (((even_residueProd hdo _).mul_left _).sub ((even_residueProd hdo _).mul_left _)).sub
      ((even_residueProd hdo _).mul_left _)
  have hd2 : Odd ((d : ℤ) ^ 2) := ((Int.odd_coe_nat d).2 hdo).pow
  simp only [defect, one_mul] at hN ⊢
  rw [abs_lt]
  obtain ⟨u, hu⟩ := hN
  obtain ⟨v, hv⟩ := hd2
  constructor <;> linarith [show -v ≤ u by linarith, show u ≤ v by linarith]

end PretzelColour
