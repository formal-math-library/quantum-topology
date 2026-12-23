/-
The pretzel parameters allowed by the signature bounds.
-/
import Canon.Lemmas.Knot.SliceRibbon.PretzelColours
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.NormNum.Prime

/-!
# Pretzel parameters allowed by the signature bounds

Let `p`, `q`, `r` be positive odd numbers with `r (p + q) = p q + m²`, as for an algebraically
slice pretzel knot `P(p, q, -r)`, and suppose that for the primes dividing `m`, and for `9`, some
character satisfies the bounds of a slice knot.  Then `r` equals `p` or `q`, or `{p, r}` or
`{q, r}` differ by four with the other parameter one, or `m² = 1` and `r` is the smallest
parameter.  The bounds leave `r - p - q` and `min p q` small, and a square between two squares
leaves a finite list, each member of which has an explicit character that is too large.

## Main statements

* `PretzelColour.eq_or_family_of_isBounded`: the classification.
-/

namespace PretzelColour

/-- The parameters `(p, q, r)` left by the general bounds, each with an order `d`, the second
colour `b` when the first is one, and a multiplier `j` at which the bound fails; `j = 0` marks a
prime that divides `q` but not both of the other two parameters. -/
def exceptions : List (ℤ × ℤ × ℤ × ℕ × ℤ × ℤ) :=
  [(7, 5, 13, 11, 8, 3), (7, 5, 17, 13, 4, 1), (13, 7, 19, 17, 14, 5), (17, 7, 27, 23, 9, 1),
   (19, 9, 25, 23, 20, 6), (9, 9, 17, 5, 1, 1), (27, 9, 37, 11, 3, 1), (11, 9, 23, 19, 16, 3),
   (31, 9, 45, 13, 2, 1), (25, 11, 31, 29, 26, 8), (13, 11, 21, 19, 15, 4),
   (37, 11, 47, 43, 19, 1), (17, 11, 29, 5, 2, 1), (45, 11, 59, 53, 33, 1),
   (19, 11, 35, 29, 7, 1), (17, 13, 25, 23, 19, 4), (47, 13, 57, 53, 24, 1),
   (23, 13, 35, 31, 28, 4), (59, 13, 73, 67, 20, 1), (27, 13, 43, 37, 22, 1),
   (15, 13, 33, 3, 0, 1), (67, 13, 85, 7, 3, 1), (57, 15, 67, 7, 1, 1), (29, 15, 41, 37, 34, 5),
   (73, 15, 87, 3, 0, 0), (35, 15, 51, 3, 0, 0), (21, 15, 39, 11, 8, 1), (85, 15, 103, 19, 12, 1),
   (39, 15, 59, 17, 6, 1), (35, 17, 47, 43, 40, 6), (23, 17, 37, 11, 2, 1),
   (87, 17, 101, 5, 1, 1), (43, 17, 59, 53, 15, 1), (27, 17, 45, 3, 0, 1),
   (103, 17, 121, 113, 26, 1), (49, 17, 69, 61, 28, 1), (115, 17, 137, 127, 74, 1),
   (101, 19, 115, 109, 34, 1), (51, 19, 67, 61, 38, 1), (33, 19, 51, 3, 0, 1),
   (121, 19, 139, 131, 96, 1), (23, 19, 43, 37, 9, 1), (59, 19, 79, 71, 33, 1),
   (37, 19, 59, 17, 10, 1), (137, 19, 159, 149, 117, 1), (25, 19, 49, 41, 38, 3),
   (65, 19, 89, 79, 45, 1), (59, 21, 75, 23, 5, 1), (39, 21, 57, 17, 14, 2),
   (139, 21, 157, 149, 35, 1), (69, 21, 89, 3, 0, 0), (159, 21, 181, 19, 13, 1),
   (31, 21, 55, 47, 44, 3), (77, 21, 101, 13, 8, 1), (175, 21, 201, 7, 0, 0),
   (45, 23, 63, 3, 0, 1), (157, 23, 175, 167, 123, 1), (33, 23, 53, 47, 28, 1),
   (79, 23, 99, 7, 1, 1), (25, 23, 47, 41, 10, 1), (181, 23, 203, 193, 75, 1),
   (37, 23, 61, 53, 50, 4), (89, 23, 113, 103, 80, 1), (57, 23, 83, 73, 12, 1),
   (201, 23, 227, 5, 2, 1), (97, 23, 125, 113, 73, 1), (89, 25, 109, 101, 48, 1),
   (59, 25, 81, 73, 52, 1), (203, 25, 225, 43, 15, 1), (43, 25, 67, 59, 56, 4),
   (101, 25, 125, 23, 16, 1), (227, 25, 253, 241, 38, 1), (25, 25, 53, 9, 1, 1),
   (47, 25, 75, 13, 5, 1), (111, 25, 139, 127, 40, 1), (35, 25, 65, 11, 8, 1),
   (71, 25, 101, 89, 42, 1), (247, 25, 277, 263, 73, 1), (225, 27, 247, 79, 61, 1),
   (27, 27, 51, 5, 1, 1), (49, 27, 73, 5, 2, 1), (113, 27, 137, 127, 23, 1),
   (253, 27, 279, 89, 72, 1), (125, 27, 153, 47, 29, 1), (41, 27, 71, 61, 58, 4),
   (81, 27, 111, 11, 3, 1), (277, 27, 307, 293, 249, 1), (135, 27, 167, 17, 5, 1),
   (31, 29, 55, 7, 3, 1), (55, 29, 79, 71, 68, 5), (125, 29, 149, 139, 81, 1),
   (43, 29, 69, 61, 12, 1), (83, 29, 109, 9, 1, 1), (279, 29, 305, 293, 242, 1),
   (61, 29, 89, 79, 13, 1), (139, 29, 167, 5, 1, 1), (47, 29, 77, 67, 64, 4),
   (91, 29, 121, 109, 52, 1), (307, 29, 337, 17, 10, 1), (37, 29, 69, 59, 44, 1),
   (151, 29, 183, 13, 7, 1), (331, 29, 365, 349, 216, 1), (305, 31, 331, 11, 7, 1),
   (39, 31, 67, 59, 26, 1), (153, 31, 181, 13, 2, 1), (53, 31, 83, 73, 70, 4),
   (101, 31, 131, 7, 1, 1), (337, 31, 367, 353, 250, 1), (167, 31, 199, 5, 2, 1),
   (57, 31, 91, 79, 63, 1), (109, 31, 143, 43, 16, 1), (365, 31, 399, 383, 333, 1),
   (45, 31, 81, 3, 0, 1), (79, 31, 115, 101, 84, 1), (179, 31, 215, 199, 147, 1)]

/-- The test made on a member of `exceptions`. -/
def IsExcluded (p q r : ℤ) (d : ℕ) (b j : ℤ) : Prop :=
  r ≠ p ∧ r ≠ q ∧ 0 < p ∧ 0 < q ∧ Odd p ∧ Odd q ∧ Odd r ∧
    ((∀ k ∈ List.range d, 2 ≤ k → d % k ≠ 0) ∨ d = 9) ∧ 3 ≤ d ∧
    ((d : ℤ) * d ∣ r * (p + q) - p * q) ∧
    ((j = 0 ∧ d ≠ 9 ∧ (d : ℤ) ∣ q ∧ (¬ (d : ℤ) ∣ p ∨ ¬ (d : ℤ) ∣ r)) ∨
      (j ≠ 0 ∧ q.natAbs.gcd d = 1 ∧ (d : ℤ) ∣ q * b - p ∧ j.natAbs.gcd d = 1 ∧
        (d : ℤ) ^ 2 ≤ |defect p q r d 1 b j|))

instance (p q r : ℤ) (d : ℕ) (b j : ℤ) : Decidable (IsExcluded p q r d b j) := by
  unfold IsExcluded
  infer_instance

/-- Every member of `exceptions` passes the test. -/
theorem isExcluded_of_mem : ∀ e ∈ exceptions,
    IsExcluded e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2 := by
  decide +kernel

/-- The test made on the values `p`, `q` and `r`. -/
def IsListed (p q r : ℤ) : Prop :=
  r = p ∨ r = q ∨ (q = 1 ∧ r = p + 4) ∨ (p = 1 ∧ r = q + 4) ∨ p < q ∨ r ≤ 0 ∨ p % 2 = 0 ∨
    ∃ e ∈ exceptions, e.1 = p ∧ e.2.1 = q ∧ e.2.2.1 = r

instance (p q r : ℤ) : Decidable (IsListed p q r) := by
  unfold IsListed
  infer_instance

/-- The finite search: `q` and the excess `e` are small and `2 m - (p + r) = 2 f` is small. -/
theorem isListed_search : ∀ q' ∈ List.range 16, ∀ e' ∈ List.range 6, ∀ f' ∈ List.range 59,
    let q : ℤ := 2 * q' + 1
    let e : ℤ := 2 * e' - 5
    let f : ℤ := f' - 29
    let K := (3 * q - e) * (q + e) - 4 * f ^ 2
    f ≠ 0 → 4 * f ∣ K → 2 ∣ K / (4 * f) - q - e →
      IsListed ((K / (4 * f) - q - e) / 2) q ((K / (4 * f) - q - e) / 2 + q + e) := by
  decide +kernel

/-- A number at least three without a proper divisor at least two is prime. -/
theorem prime_of_isExcluded {d : ℕ} (h3 : 3 ≤ d)
    (h : ∀ k ∈ List.range d, 2 ≤ k → d % k ≠ 0) : d.Prime := by
  refine Nat.prime_def_lt'.2 ⟨by omega, fun k hk hkd hdiv => ?_⟩
  exact h k (List.mem_range.2 hkd) hk (Nat.mod_eq_zero_of_dvd hdiv)

variable {p q r m : ℤ}

/-- The characters that a slice knot supplies at the orders used. -/
def HasBoundedColours (p q r m : ℤ) : Prop :=
  (∀ P : ℕ, P.Prime → (P : ℤ) ∣ m →
    ∃ a b : ℤ, ¬ ((P : ℤ) ∣ a ∧ (P : ℤ) ∣ b) ∧ IsBounded p q r P a b) ∧
  ((9 : ℤ) ∣ m →
    (∀ a b : ℤ, ¬ (3 ∣ a ∧ 3 ∣ b) → IsBounded p q r 3 a b) ∨
      ∃ a b : ℤ, ¬ (3 ∣ a ∧ 3 ∣ b) ∧ IsBounded p q r 3 a b ∧ 9 ∣ p * a - q * b ∧
        9 ∣ p * a - r * (a + b) ∧ (IsCoprime (p * a) 9 → IsBounded p q r 9 a b))

/-- The roles of `p` and `q` may be exchanged. -/
theorem HasBoundedColours.swap (h : HasBoundedColours p q r m) : HasBoundedColours q p r m := by
  refine ⟨fun P hP hPm => ?_, fun h9 => ?_⟩
  · obtain ⟨a, b, hab, hb⟩ := h.1 P hP hPm
    exact ⟨b, a, fun e => hab e.symm, hb.swap⟩
  · rcases h.2 h9 with hall | ⟨a, b, hab, h3, d1, d2, hb⟩
    · exact Or.inl fun a b e => (hall b a fun e' => e e'.symm).swap
    · refine Or.inr ⟨b, a, fun e => hab e.symm, h3.swap, (dvd_neg.2 d1).trans (dvd_of_eq (by ring)),
        (dvd_sub d2 d1).trans (dvd_of_eq (by ring)), fun hc => (hb ?_).swap⟩
      obtain ⟨x, y, hxy⟩ := hc
      obtain ⟨t, ht⟩ := d1
      exact ⟨x, y - x * t, by linear_combination hxy + x * ht⟩

section

variable (hp : 0 < p) (hq : 0 < q) (hpo : Odd p) (hqo : Odd q) (hro : Odd r)
  (hne : r ≠ p ∧ r ≠ q) (h : HasBoundedColours p q r m)
include hp hq hpo hqo hro hne h

omit h in
/-- Bounded colours at a prime, not both zero, are all three non-zero. -/
theorem units_of_isBounded {P : ℕ} [Fact P.Prime] (h3 : 3 ≤ P) {a b : ℤ}
    (hb : IsBounded p q r P a b) (hab : ¬ ((P : ℤ) ∣ a ∧ (P : ℤ) ∣ b)) :
    ¬ (P : ℤ) ∣ a ∧ ¬ (P : ℤ) ∣ b ∧ ¬ (P : ℤ) ∣ a + b := by
  refine ⟨fun ha => hne.2 ?_, fun hb0 => hne.1 ?_, not_dvd_third h3 hp hq hpo hqo hb hab⟩
  · have := sub_eq_zero_of_dvd h3 hqo hro hb ha fun hb0 => hab ⟨ha, hb0⟩
    omega
  · have := sub_eq_zero_of_dvd h3 hpo hro hb.swap hb0 fun ha => hab ⟨ha, hb0⟩
    omega

/-- At a prime dividing `m` none of the three colours vanishes. -/
theorem exists_units_prime {P : ℕ} (hP : P.Prime) (h3 : 3 ≤ P) (hPm : (P : ℤ) ∣ m) :
    ∃ a b : ℤ, IsBounded p q r P a b ∧ ¬ (P : ℤ) ∣ a ∧ ¬ (P : ℤ) ∣ b ∧ ¬ (P : ℤ) ∣ a + b := by
  have := Fact.mk hP
  obtain ⟨a, b, hab, hb⟩ := h.1 P hP hPm
  exact ⟨a, b, hb, units_of_isBounded hp hq hpo hqo hro hne h3 hb hab⟩

/-- At the order nine some colours are units, and bounded unless nine divides the excess. -/
theorem exists_units_nine (h9 : (9 : ℤ) ∣ m) :
    ∃ a b : ℤ, IsCoprime a 9 ∧ IsCoprime b 9 ∧ IsCoprime (a + b) 9 ∧
      ((3 ∣ q ∧ 9 ∣ r - p - q) ∨ IsBounded p q r 9 a b) := by
  have := Fact.mk Nat.prime_three
  rcases h.2 h9 with hall | ⟨a, b, hab, h₃, d1, d2, hb⟩
  · have h01 := hall 0 1 (by norm_num)
    have := units_of_isBounded (P := 3) hp hq hpo hqo hro hne le_rfl h01 (by norm_num)
    exact absurd (dvd_zero _) this.1
  obtain ⟨ha, hb0, hc⟩ := units_of_isBounded (P := 3) hp hq hpo hqo hro hne le_rfl h₃ hab
  push_cast at ha hb0 hc
  have h3 : Prime (3 : ℤ) := Int.prime_three
  have cop : ∀ x : ℤ, ¬ 3 ∣ x → IsCoprime x 9 := fun x hx => by
    have := (h3.coprime_iff_not_dvd.2 hx).symm.pow_right (n := 2)
    norm_num at this
    exact this
  refine ⟨a, b, cop a ha, cop b hb0, cop (a + b) hc, ?_⟩
  by_cases h3p : (3 : ℤ) ∣ p
  · -- `a ≡ b` modulo three, so `p' ≡ q' ≡ - r'`
    have e1 : (3 : ℤ) ∣ p * a - q * b := (by norm_num : (3 : ℤ) ∣ 9).trans d1
    have e2 : (3 : ℤ) ∣ p * a - r * (a + b) := (by norm_num : (3 : ℤ) ∣ 9).trans d2
    have hq3 : (3 : ℤ) ∣ q := (h3.dvd_or_dvd ((dvd_sub (h3p.mul_right a) e1).trans
      (dvd_of_eq (by ring : _ = q * b)))).resolve_right hb0
    have hr3 : (3 : ℤ) ∣ r := (h3.dvd_or_dvd ((dvd_sub (h3p.mul_right a) e2).trans
      (dvd_of_eq (by ring : _ = r * (a + b))))).resolve_right hc
    obtain ⟨t, ht⟩ : (3 : ℤ) ∣ a - b := by
      have h1 : a % 3 = 1 ∨ a % 3 = 2 := by omega
      have h2 : b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
    obtain ⟨p', rfl⟩ := h3p
    obtain ⟨q', rfl⟩ := hq3
    obtain ⟨r', rfl⟩ := hr3
    obtain ⟨s, hs⟩ := d1
    obtain ⟨u, hu⟩ := d2
    -- twice the excess times `b` is a multiple of nine
    have key : (9 : ℤ) ∣ 2 * b * (3 * r' - 3 * p' - 3 * q') :=
      ⟨2 * s - u - p' * b - p' * t - r' * t, by
        linear_combination 2 * hs - hu - 3 * (p' + r') * ht⟩
    have hb2 : IsCoprime (2 * b) (9 : ℤ) :=
      IsCoprime.mul_left ⟨-4, 1, by norm_num⟩ (cop b hb0)
    exact Or.inl ⟨dvd_mul_right 3 q', hb2.symm.dvd_of_dvd_mul_left key⟩
  · exact Or.inr (hb ((cop p h3p).mul_left (cop a ha)))

/-- No member of `exceptions` has bounded colours. -/
theorem not_mem_exceptions (hD : r * (p + q) = p * q + m ^ 2) {d : ℕ} {b j : ℤ}
    (he : IsExcluded p q r d b j) : False := by
  obtain ⟨-, -, -, -, -, -, -, hdp, hd3, hdd, hcase⟩ := he
  have hdm : (d : ℤ) ∣ m := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero, sq]
    exact hdd.trans (dvd_of_eq (by linear_combination hD))
  rcases hcase with ⟨-, h9, hdq, hpr⟩ | ⟨-, hqd, hqb, hjd, hbig⟩
  · have hP := prime_of_isExcluded hd3 (hdp.resolve_right h9)
    have := Fact.mk hP
    have hP' : Prime (d : ℤ) := Nat.prime_iff_prime_int.1 hP
    obtain ⟨a, b, hb, ha, -, hc⟩ := exists_units_prime hp hq hpo hqo hro hne h hP hd3 hdm
    have hp' := (dvd_add (hdq.mul_right b) hb.dvd_first).trans (dvd_of_eq (by ring : _ = p * a))
    have hr' := (dvd_sub hp' hb.dvd_third).trans (dvd_of_eq (by ring : _ = r * (a + b)))
    exact hpr.elim (fun e => e ((hP'.dvd_or_dvd hp').resolve_right ha))
      fun e => e ((hP'.dvd_or_dvd hr').resolve_right hc)
  · have hqd' : IsCoprime q (d : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime]; simpa using hqd
    obtain ⟨a, b', hb, hca⟩ : ∃ a b', IsBounded p q r d a b' ∧ IsCoprime a (d : ℤ) := by
      rcases hdp with hprime | rfl
      · have hP := prime_of_isExcluded hd3 hprime
        obtain ⟨a, b', hb, ha, -, -⟩ := exists_units_prime hp hq hpo hqo hro hne h hP hd3 hdm
        exact ⟨a, b', hb, ((Nat.prime_iff_prime_int.1 hP).coprime_iff_not_dvd.2 ha).symm⟩
      · obtain ⟨a, b', ha, -, -, ⟨e, -⟩ | hb⟩ := exists_units_nine hp hq hpo hqo hro hne h hdm
        · have h3 : IsCoprime q (3 : ℤ) := hqd'.of_isCoprime_of_dvd_right (by norm_num)
          have := Int.isUnit_iff_natAbs_eq.1 (h3.isUnit_of_dvd' e dvd_rfl)
          norm_num at this
        · exact ⟨a, b', hb, ha⟩
    have hbb : (d : ℤ) ∣ b' - a * b := hqd'.symm.dvd_of_dvd_mul_left
      ((dvd_add hb.dvd_first (hqb.mul_left a)).neg_right.trans (dvd_of_eq (by ring)))
    obtain ⟨u, v, huv⟩ := hca
    have hju : IsCoprime (j * u) (d : ℤ) :=
      (by rw [Int.isCoprime_iff_nat_coprime]; simpa using hjd : IsCoprime j (d : ℤ)).mul_left
        ⟨a, v, by linear_combination huv⟩
    have e1 : residueProd d (j * u * a) = residueProd d (j * 1) :=
      residueProd_congr ⟨-(j * v), by linear_combination j * huv⟩
    obtain ⟨k, hk⟩ := hbb
    have e2 : residueProd d (j * u * b') = residueProd d (j * b) :=
      residueProd_congr ⟨j * u * k - j * b * v, by linear_combination j * u * hk + j * b * huv⟩
    have e3 : residueProd d (j * u * (a + b')) = residueProd d (j * (1 + b)) :=
      residueProd_congr ⟨j * u * k - j * v * (1 + b), by
        linear_combination j * u * hk + j * (1 + b) * huv⟩
    have := hb.abs_lt (j * u) hju
    simp only [defect, e1, e2, e3] at this
    simp only [defect] at hbig
    omega

/-- The excess is at most five, and one of the first two parameters at most `31`. -/
theorem small_of_isBounded (hD : r * (p + q) = p * q + m ^ 2) (hm : m ^ 2 ≠ 1) :
    |r - p - q| ≤ 5 ∧ (p ≤ 31 ∨ q ≤ 31) := by
  have hmo : Odd (m ^ 2) := by
    rw [show m ^ 2 = r * (p + q) - p * q by linarith]
    exact ((hpo.add_odd hqo).mul_left r).sub_odd (hpo.mul hqo)
  have hn2 : ¬ 2 ∣ m.natAbs := fun e => by
    rw [← Int.natCast_dvd] at e
    exact Int.not_even_iff_odd.2 hmo (even_iff_two_dvd.2 (e.trans (dvd_pow_self m two_ne_zero)))
  have hn1 : m.natAbs ≠ 1 := fun e => hm (by rw [← Int.natAbs_sq m, e]; norm_num)
  by_cases h5 : ∃ P : ℕ, P.Prime ∧ 5 ≤ P ∧ P ∣ m.natAbs
  · obtain ⟨P, hP, hP5, hPm⟩ := h5
    have := Fact.mk hP
    obtain ⟨a, b, hb, ha, hb0, hc⟩ :=
      exists_units_prime hp hq hpo hqo hro hne h hP (by omega) (Int.natCast_dvd.2 hPm)
    have hP' := Nat.prime_iff_prime_int.1 hP
    exact ⟨abs_excess_le_five hb ha hb0 hc, le_thirtyOne hP5 (hP.odd_of_ne_two (by omega))
      (abs_excess_le_five hb ha hb0 hc) hb (hP'.coprime_iff_not_dvd.2 ha).symm
      (hP'.coprime_iff_not_dvd.2 hb0).symm (hP'.coprime_iff_not_dvd.2 hc).symm⟩
  · have honly : ∀ P : ℕ, P.Prime → P ∣ m.natAbs → P = 3 := fun P hP hPm => by
      have h4 : P ≠ 4 := fun e => by subst e; norm_num at hP
      have h2 : P ≠ 2 := fun e => hn2 (e ▸ hPm)
      have := hP.two_le
      have : P < 5 := by
        by_contra hc
        exact h5 ⟨P, hP, by omega, hPm⟩
      omega
    obtain ⟨P, hP, hPm⟩ := Nat.exists_prime_and_dvd hn1
    obtain rfl := honly P hP hPm
    have h3m : (3 : ℤ) ∣ m := Int.natCast_dvd.2 hPm
    have := Fact.mk hP
    obtain ⟨a, b, hb, ha, hb0, hc⟩ := exists_units_prime hp hq hpo hqo hro hne h hP le_rfl h3m
    have hexc := abs_excess_le_five hb ha hb0 hc
    refine ⟨hexc, ?_⟩
    by_cases h9 : (9 : ℤ) ∣ m
    · obtain ⟨a, b, ha, hb0, hc, ⟨-, h9e⟩ | hb⟩ :=
        exists_units_nine hp hq hpo hqo hro hne h h9
      · obtain ⟨k, hk⟩ := h9e
        obtain ⟨s, hs⟩ := (hro.sub_odd hpo).sub_odd hqo
        rw [abs_le] at hexc
        omega
      · exact le_thirtyOne (d := 9) (by norm_num) (by decide) hexc hb ha hb0 hc
    · -- `|m| = 3`
      have h3 : m.natAbs = 3 := by
        obtain ⟨k, hk⟩ := hPm
        by_contra hne3
        obtain ⟨Q, hQ, hQk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
        obtain rfl := honly Q hQ (hk ▸ hQk.mul_left 3)
        obtain ⟨l, rfl⟩ := hQk
        exact h9 ((Int.natCast_dvd (n := m) (m := 9)).2 ⟨l, by omega⟩)
      have hm9 : m ^ 2 = 9 := by rw [← Int.natAbs_sq m, h3]; norm_num
      rw [abs_le] at hexc
      by_contra hcon
      rw [not_or, not_le, not_le] at hcon
      nlinarith

end

/-- **The parameters allowed by the signature bounds.** -/
theorem eq_or_family_of_isBounded (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hpo : Odd p)
    (hqo : Odd q) (hro : Odd r) (hD : r * (p + q) = p * q + m ^ 2)
    (h : HasBoundedColours p q r m) :
    r = p ∨ r = q ∨ (q = 1 ∧ r = p + 4) ∨ (p = 1 ∧ r = q + 4) ∨
      (m ^ 2 = 1 ∧ r < p ∧ r < q) := by
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨hrp, hrq, hf1, hf2, hone⟩ := hcon
  wlog hle : q ≤ p generalizing p q
  · exact this hq hp hqo hpo (by linarith) h.swap hrq hrp hf2 hf1
      (fun e => hone ⟨e.1, e.2.2, e.2.1⟩) (by omega)
  by_cases hm : m ^ 2 = 1
  · have h2 : ¬ (r < p ∧ r < q) := fun e => hone ⟨hm, e⟩
    have hrq' : q < r := by omega
    nlinarith [mul_pos hp (show 0 < r - q by omega), mul_pos hq hr]
  obtain ⟨hexc, hsmall⟩ := small_of_isBounded hp hq hpo hqo hro ⟨hrp, hrq⟩ h hD hm
  rw [abs_le] at hexc
  -- `|2 m|` lies within `2 f` of `p + r`
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℤ, 0 ≤ M ∧ m ^ 2 = M ^ 2 := ⟨|m|, abs_nonneg m, (sq_abs m).symm⟩
  obtain ⟨N, hN⟩ := hpo.add_odd hro
  set e := r - p - q
  have hfac : 4 * (M - N) * (p + r + (M - N)) = (3 * q - e) * (q + e) := by
    linear_combination -4 * hM - 4 * hD + (p + r - 2 * N + 4 * M) * hN
  have hf0 : M - N ≠ 0 := fun hz => by
    rw [hz, mul_zero, zero_mul] at hfac
    rcases mul_eq_zero.1 hfac.symm with hz' | hz'
    · exact hf1 ⟨by omega, by omega⟩
    · omega
  have hq31 : q ≤ 31 := by omega
  have hfb : -29 ≤ M - N ∧ M - N ≤ 29 := by
    have hN0 : 0 < N := by omega
    have h1 : 4 * (M - N) ^ 2 ≤ |(3 * q - e) * (q + e)| := by
      rw [← hfac, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 4),
        ← sq_abs (M - N), sq, ← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [abs_of_nonneg (show 0 ≤ p + r + (M - N) by omega), abs_le]
      omega
    have h2 : |(3 * q - e) * (q + e)| ≤ 98 * 36 := by
      rw [abs_mul]
      exact mul_le_mul (by rw [abs_le]; omega) (by rw [abs_le]; omega) (abs_nonneg _) (by norm_num)
    constructor <;> nlinarith
  obtain ⟨q', hq'⟩ : ∃ q' : ℕ, q = 2 * (q' : ℤ) + 1 := by
    obtain ⟨k, hk⟩ := hqo
    exact ⟨k.toNat, by omega⟩
  obtain ⟨e', he'⟩ : ∃ e' : ℕ, e = 2 * (e' : ℤ) - 5 := by
    obtain ⟨k, hk⟩ := (hro.sub_odd hpo).sub_odd hqo
    exact ⟨(k + 3).toNat, by omega⟩
  obtain ⟨f', hf'⟩ : ∃ f' : ℕ, M - N = (f' : ℤ) - 29 := ⟨(M - N + 29).toNat, by omega⟩
  have hs := isListed_search q' (List.mem_range.2 (by omega)) e' (List.mem_range.2 (by omega))
    f' (List.mem_range.2 (by omega))
  simp only [← hq', ← he', ← hf'] at hs
  have hK : (3 * q - e) * (q + e) - 4 * (M - N) ^ 2 = 4 * (M - N) * (p + r) := by
    linear_combination -hfac
  rw [hK, Int.mul_ediv_cancel_left _ (by omega : 4 * (M - N) ≠ 0)] at hs
  have hs' := hs hf0 (dvd_mul_right _ _) ⟨p, by omega⟩
  rw [show (p + r - q - e) / 2 = p by omega, show p + q + e = r by omega] at hs'
  rcases hs' with hh | hh | hh | hh | hh | hh | hh | ⟨x, hx, h1, h2, h3⟩
  · exact hrp hh
  · exact hrq hh
  · exact hf1 hh
  · exact hf2 hh
  · omega
  · omega
  · obtain ⟨k, hk⟩ := hpo; omega
  · subst h1 h2 h3
    exact not_mem_exceptions hp hq hpo hqo hro ⟨hrp, hrq⟩ h hD (isExcluded_of_mem x hx)

end PretzelColour
