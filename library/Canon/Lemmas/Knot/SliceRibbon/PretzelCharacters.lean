/-
From lens defects at each character to bounded colours of the pretzel graph.
-/
import Canon.Lemmas.Knot.SliceRibbon.PretzelCases
import Canon.Lemmas.Knot.SliceRibbon.PretzelLens

/-!
# Bounded colours from the characters of a slice pretzel knot

For `P(p, q, -r)` a character of order `d` is given by its colours `a`, `b` on the first two
meridians.  When the regular fibre has a unit value the three fibres are refilled along `c + k h`
with `p k₁ ≡ q k₂ ≡ -r k₃ ≡ 1` modulo `d`, sum zero and the signs `+`, `-`, `-`; when it has
value zero, along `h`.  The bounds on the fibre terms give `|N| < d²` at each multiple, so the
colours of a set of characters closed under multiples are bounded.

## Main statements

* `PretzelColour.exists_refillings`: the `k`'s.
* `PretzelColour.hasBoundedColours_of_lensDefects`: the colours are bounded.
-/

namespace PretzelColour

variable {p q r m : ℤ}

/-- **The refillings.**  For parameters prime to `d` with `d ∣ r (p + q) - p q` there are three
inverses of sum zero, the first positive and the others negative, with no `|p k - 1|` zero. -/
theorem exists_refillings {d : ℕ} (hd : 0 < d) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (cq : IsCoprime q (d : ℤ)) (cr : IsCoprime r (d : ℤ))
    (hm : (d : ℤ) ∣ r * (p + q) - p * q) :
    ∃ k₁ k₂ k₃ : ℤ, k₁ + k₂ + k₃ = 0 ∧ (d : ℤ) ∣ p * k₁ - 1 ∧ (d : ℤ) ∣ q * k₂ - 1 ∧
      (d : ℤ) ∣ -r * k₃ - 1 ∧ 0 < p * k₁ - 1 ∧ q * k₂ - 1 < 0 ∧ 0 < -r * k₃ - 1 := by
  obtain ⟨u, u', hu⟩ := cq
  obtain ⟨v, v', hv⟩ := cr
  have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
  obtain ⟨k₂, hk₂, h₂⟩ : ∃ k : ℤ, k ≤ -2 ∧ (d : ℤ) ∣ q * k - 1 := by
    refine ⟨u - d * (|u| + 2), ?_, ⟨-u' - q * (|u| + 2), by linear_combination hu⟩⟩
    nlinarith [le_abs_self u, abs_nonneg u]
  obtain ⟨k₃, hk₃, h₃⟩ : ∃ k : ℤ, k ≤ -2 ∧ (d : ℤ) ∣ -r * k - 1 := by
    refine ⟨-v - d * (|v| + 2), ?_, ⟨-v' + r * (|v| + 2), by linear_combination hv⟩⟩
    nlinarith [neg_le_abs v, abs_nonneg v]
  -- `q r (p k₁ - 1) ≡ r p - (p q) + r q - ...` vanishes modulo `d`
  have hqr : IsCoprime (d : ℤ) (q * r) :=
    (IsCoprime.mul_left (⟨u, u', hu⟩ : IsCoprime q (d : ℤ)) ⟨v, v', hv⟩).symm
  have h₁ : (d : ℤ) ∣ p * (-(k₂ + k₃)) - 1 := by
    refine hqr.dvd_of_dvd_mul_left ((dvd_sub (dvd_sub ((h₂.mul_left (-p * r))) ((h₃.mul_left (-p * q)))) hm).trans
      (dvd_of_eq ?_))
    ring
  refine ⟨-(k₂ + k₃), k₂, k₃, by ring, h₁, h₂, h₃, by nlinarith, by nlinarith, by nlinarith⟩

/-- **Bounded colours from the characters.**  A family of colours with the congruences, closed
under multiples prime to the order, with one of each prime order dividing `m`, at nine with one of
order nine or all of order three, and with the two bounds of a slice knot. -/
theorem hasBoundedColours_of_lensDefects (S : ℕ → ℤ → ℤ → Prop) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hm : r * (p + q) = p * q + m ^ 2) (hmo : Odd m)
    (hrel : ∀ {d a b}, S d a b → (d : ℤ) ∣ p * a - q * b ∧ (d : ℤ) ∣ p * a - r * (a + b))
    (hmul : ∀ {d a b j}, S d a b → IsCoprime j (d : ℤ) → S d (j * a) (j * b))
    (hprime : ∀ P : ℕ, P.Prime → (P : ℤ) ∣ m →
      ∃ a b, ¬ ((P : ℤ) ∣ a ∧ (P : ℤ) ∣ b) ∧ S P a b)
    (hnine : (9 : ℤ) ∣ m → (∀ a b, ¬ (3 ∣ a ∧ 3 ∣ b) → S 3 a b) ∨
      ∃ a b, ¬ (3 ∣ a ∧ 3 ∣ b) ∧ S 3 a b ∧ S 9 a b)
    (hunit : ∀ {d : ℕ} {a b k₁ k₂ k₃ : ℤ}, S d a b → IsCoprime (p * a) (d : ℤ) →
      k₁ + k₂ + k₃ = 0 → (d : ℤ) ∣ p * k₁ - 1 → (d : ℤ) ∣ q * k₂ - 1 → (d : ℤ) ∣ -r * k₃ - 1 →
      0 < p * k₁ - 1 → q * k₂ - 1 < 0 → 0 < -r * k₃ - 1 →
      |fibreTerm p k₁ d (a % d) + fibreTerm q k₂ d (b % d) +
        fibreTerm (-r) k₃ d ((a + b) % d) - 1| ≤ 1)
    (hzero : ∀ {d : ℕ} {a b : ℤ}, S d a b → d.Prime → (d : ℤ) ∣ p * a →
      |zeroFibreTerm r.natAbs d (a + b) - zeroFibreTerm p.natAbs d a -
        zeroFibreTerm q.natAbs d b| ≤ 2) :
    HasBoundedColours p q r m := by
  have hbounded : ∀ {d : ℕ} {a b : ℤ}, S d a b → 3 ≤ d → (d : ℤ) ∣ m →
      (d.Prime ∨ IsCoprime (p * a) (d : ℤ)) → IsBounded p q r d a b := by
    intro d a b hS hd hdm hcase
    obtain ⟨d1, d2⟩ := hrel hS
    refine ⟨d1, d2, fun j hj => ?_⟩
    have hS' := hmul hS hj
    obtain ⟨d1', d2'⟩ := hrel hS'
    have hdef : defect p q r d a b j = defect p q r d (j * a) (j * b) 1 := by
      simp only [defect, one_mul, mul_add]
    rw [hdef]
    have hd0 : (d : ℤ) ≠ 0 := by omega
    by_cases hh : (d : ℤ) ∣ p * (j * a)
    · have hP : d.Prime := hcase.resolve_right fun hc => by
        have h1 := (IsCoprime.mul_left hj hc).isUnit_of_dvd'
          (hh.trans (dvd_of_eq (by ring : p * (j * a) = j * (p * a)))) dvd_rfl
        rw [Int.isUnit_iff] at h1
        omega
      have hP' : Prime (d : ℤ) := Nat.prime_iff_prime_int.1 hP
      have hdiv : ∀ x y : ℤ, (d : ℤ) ∣ x * y → y % (d : ℤ) ≠ 0 → d ∣ x.natAbs := fun x y hxy hy =>
        Int.natCast_dvd.1 ((hP'.dvd_or_dvd hxy).resolve_right
          fun e => hy (Int.emod_eq_zero_of_dvd e))
      have hlt := abs_defect_lt_of_zeroLensDefects (p := p.natAbs) (q := q.natAbs) (r := r.natAbs)
        (a := j * a) (b := j * b) hP.two_le (hP.odd_of_ne_two (by omega)) (by omega) (by omega)
        (by omega) (hdiv _ _ hh) (hdiv _ _ ((dvd_sub hh d1').trans (dvd_of_eq (by ring))))
        (hdiv _ _ ((dvd_sub hh d2').trans (dvd_of_eq (by ring)))) (hzero hS' hP hh)
      rwa [Int.natAbs_of_nonneg hp.le, Int.natAbs_of_nonneg hq.le, Int.natAbs_of_nonneg hr.le]
        at hlt
    · have hc : IsCoprime (p * (j * a)) (d : ℤ) := by
        rcases hcase with hP | hc
        · exact ((Nat.prime_iff_prime_int.1 hP).coprime_iff_not_dvd.2 hh).symm
        · rw [mul_left_comm]
          exact hj.mul_left hc
      set a' := j * a
      set b' := j * b
      have cq : IsCoprime (q * b') (d : ℤ) := by
        obtain ⟨x, y, hxy⟩ := hc
        obtain ⟨t, ht⟩ := d1'
        exact ⟨x, y + x * t, by linear_combination hxy - x * ht⟩
      have cr : IsCoprime (r * (a' + b')) (d : ℤ) := by
        obtain ⟨x, y, hxy⟩ := hc
        obtain ⟨t, ht⟩ := d2'
        exact ⟨x, y + x * t, by linear_combination hxy - x * ht⟩
      have hres : ∀ x y : ℤ, IsCoprime (x * y) (d : ℤ) → 0 < y % d ∧ y % d < d := fun x y h =>
        ⟨lt_of_le_of_ne (Int.emod_nonneg _ hd0) fun e => by
          have h1 := (h.of_mul_left_right).isUnit_of_dvd' (Int.dvd_of_emod_eq_zero e.symm) dvd_rfl
          rw [Int.isUnit_iff] at h1
          omega, Int.emod_lt_of_pos _ (by omega)⟩
      obtain ⟨k₁, k₂, k₃, hk, h₁, h₂, h₃, s₁, s₂, s₃⟩ := exists_refillings (by omega) hp hq hr
        cq.of_mul_left_left cr.of_mul_left_left
        ((dvd_mul_of_dvd_right hdm m).trans (dvd_of_eq (by linear_combination -hm)))
      have hmod : ∀ x : ℤ, (d : ℤ) ∣ x - x % d := fun x => ⟨x / d, by rw [Int.emod_def]; ring⟩
      have hlt := abs_defect_lt_of_lensDefects (a := a' % d) (b := b' % d) (c := (a' + b') % d)
        (by omega) hp hq hr hk h₁ h₂ h₃ s₁.ne' s₂.ne s₃.ne' (hres _ _ hc) (hres _ _ cq)
        (hres _ _ cr)
        ((dvd_sub (dvd_sub (hmod (a' + b')) (hmod a')) (hmod b')).trans (dvd_of_eq (by ring)))
        ((dvd_sub (dvd_sub d1' ((hmod a').mul_left p)) ((hmod b').mul_left (-q))).trans
          (dvd_of_eq (by ring)))
        ((dvd_sub (dvd_sub d2' ((hmod a').mul_left p)) ((hmod (a' + b')).mul_left (-r))).trans
          (dvd_of_eq (by ring)))
        (fun e => hh ((dvd_add e ((hmod a').mul_left p)).trans (dvd_of_eq (by ring))))
        (hunit hS' hc hk h₁ h₂ h₃ s₁ s₂ s₃)
      simp only [defect, one_mul, residueProd, Int.emod_emod_of_dvd _ (dvd_refl (d : ℤ))] at hlt ⊢
      rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod] at hlt
      exact hlt
  have h3 : ∀ d : ℕ, d.Prime → (d : ℤ) ∣ m → 3 ≤ d := fun d hP hdm => by
    rcases hP.eq_two_or_odd with rfl | h
    · exact absurd (even_iff_two_dvd.2 hdm) (Int.not_even_iff_odd.2 hmo)
    · have := hP.two_le
      omega
  refine ⟨fun P hP hPm => ?_, fun h9 => ?_⟩
  · obtain ⟨a, b, hab, hS⟩ := hprime P hP hPm
    exact ⟨a, b, hab, hbounded hS (h3 P hP hPm) hPm (Or.inl hP)⟩
  have h3m : ((3 : ℕ) : ℤ) ∣ m := (by norm_num : (3 : ℤ) ∣ 9).trans h9
  rcases hnine h9 with hall | ⟨a, b, hab, hS₃, hS₉⟩
  · exact Or.inl fun a b hab =>
      hbounded (hall a b hab) le_rfl h3m (Or.inl Nat.prime_three)
  · refine Or.inr ⟨a, b, hab, hbounded hS₃ le_rfl h3m (Or.inl Nat.prime_three), ?_, ?_,
      fun hc => hbounded hS₉ (by norm_num) h9 (Or.inr hc)⟩
    exacts [(hrel hS₉).1, (hrel hS₉).2]

end PretzelColour
