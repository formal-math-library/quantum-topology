/-
The parameters of the knots on the fibre of the trefoil and of the figure eight knot.
-/
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-!
# Parameters of the knots on a fibre of genus one

A curve of class `v` on a fibre of genus one, with Seifert matrix `(A B; C D)`, has surface
framing `θ v v`, and a curve of class `w` on the other copy of the fibre, with `v, w` of
determinant one, links it `θ w v` times.  The Seifert matrices of determinant `e = ±1` are those
of the trefoil and of the figure eight knot; the pairs `(|θ v v|, θ w v)` are the pairs `(p, k)`
with `p ∣ k² + k + e`, up to the sign of `k` and its inverse modulo `p`.

The binary forms of discriminant `1 - 4 e` make one class up to sign: this is the descent on the
leading coefficient.

## Main definitions

* `FloerLinks.Greene.Fibre.seifertPairing A B C D u v`: the Seifert pairing of two classes.

## Main results

* `FloerLinks.Greene.Fibre.exists_normalForm`: a form of discriminant `-3` or `5` is, up to
  sign, `x² + x y + y²` or `x² + x y - y²`.
* `FloerLinks.Greene.Fibre.exists_classes_of_dvd`: every pair of type VII or VIII comes from
  two classes on the fibre.
-/

namespace FloerLinks.Greene.Fibre

/-- The Seifert pairing of the classes `u` and `v` on a fibre with Seifert matrix `(A B; C D)`. -/
def seifertPairing (A B C D : ℤ) (u v : ℤ × ℤ) : ℤ :=
  A * u.1 * v.1 + B * u.1 * v.2 + C * u.2 * v.1 + D * u.2 * v.2

/-- The value of the binary form with coefficients `a`, `b`, `c` at a vector. -/
private def formValue (a b c : ℤ) (x : ℤ × ℤ) : ℤ :=
  a * x.1 ^ 2 + b * x.1 * x.2 + c * x.2 ^ 2

/-- The polar pairing of the binary form with coefficients `a`, `b`, `c`. -/
private def formPairing (a b c : ℤ) (x y : ℤ × ℤ) : ℤ :=
  2 * a * x.1 * y.1 + b * (x.1 * y.2 + x.2 * y.1) + 2 * c * x.2 * y.2

/-- An integral binary form of discriminant `1 - 4 e`, `e = ±1`, takes the shape
`s (x² + x y + e y²)` in some basis. -/
theorem exists_normalForm {e : ℤ} (he : e = 1 ∨ e = -1) (a b c : ℤ)
    (h : b ^ 2 - 4 * a * c = 1 - 4 * e) :
    ∃ (s : ℤ) (x y : ℤ × ℤ), s * s = 1 ∧
      (x.1 * y.2 - x.2 * y.1) * (x.1 * y.2 - x.2 * y.1) = 1 ∧
      a * x.1 ^ 2 + b * x.1 * x.2 + c * x.2 ^ 2 = s ∧
      2 * a * x.1 * y.1 + b * (x.1 * y.2 + x.2 * y.1) + 2 * c * x.2 * y.2 = s ∧
      a * y.1 ^ 2 + b * y.1 * y.2 + c * y.2 ^ 2 = s * e := by
  induction hn : a.natAbs using Nat.strong_induction_on generalizing a b c with
  | _ n ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · exfalso
      rcases he with rfl | rfl
      · linarith [sq_nonneg b]
      · have hb : b ^ 2 = 5 := by linarith
        have hb' : b ≤ 2 := by by_contra hlt; nlinarith
        have hb'' : -2 ≤ b := by by_contra hlt; nlinarith
        interval_cases b <;> norm_num at hb
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, -|a| ≤ b + 2 * a * m ∧ b + 2 * a * m < |a| := by
        have h2 : 0 < 2 * |a| := by positivity
        have h0 := Int.emod_nonneg (b + |a|) h2.ne'
        have h1 := Int.emod_lt_of_pos (b + |a|) h2
        have hd := Int.emod_add_mul_ediv (b + |a|) (2 * |a|)
        obtain hp | hp := abs_choice a <;> rw [hp] at h0 h1 hd ⊢
        · exact ⟨-((b + a) / (2 * a)), by linarith, by linarith⟩
        · exact ⟨(b + -a) / (2 * -a), by linarith, by linarith⟩
      have h' : (b + 2 * a * m) ^ 2 - 4 * a * (a * m ^ 2 + b * m + c) = 1 - 4 * e := by
        linear_combination h
      generalize hB : b + 2 * a * m = b' at hm h'
      generalize hC : a * m ^ 2 + b * m + c = c' at h'
      by_cases h1 : |a| = 1
      · have hb0 : b' = -1 := by
          have : b' = -1 ∨ b' = 0 := by omega
          refine this.resolve_right ?_
          rintro rfl
          have : 4 * (e - a * c') = 1 := by linarith
          omega
        subst hb0
        have haa : a * a = 1 := by rw [← abs_mul_abs_self, h1, one_mul]
        have hc' : c' = a * e := by
          have : a * c' = e := by linarith
          linear_combination a * this - c' * haa
        refine ⟨a, (1, 0), (-(a * m), -a), haa, by linear_combination haa, by ring, ?_, ?_⟩
        · linear_combination (-a) * hB
        · linear_combination (a * a) * hC + (a * a) * hc' + (a * e) * haa
      · have h2 : 2 ≤ |a| := by have := abs_pos.2 ha; omega
        have hlt : c'.natAbs < n := by
          have hsq : b' ^ 2 ≤ a ^ 2 := by
            rw [← sq_abs a]
            exact sq_le_sq' hm.1 hm.2.le
          have hbound : 4 * (|a| * |c'|) ≤ a ^ 2 + 5 := by
            rw [← abs_mul]
            have hb2 := sq_nonneg b'
            rcases abs_choice (a * c') with hac | hac <;> rcases he with rfl | rfl <;>
              rw [hac] <;> linarith
          have : |c'| < |a| := by
            by_contra hge
            rw [not_lt] at hge
            have : |a| * |a| ≤ |a| * |c'| := mul_le_mul_of_nonneg_left hge (abs_nonneg a)
            nlinarith [sq_abs a, mul_le_mul h2 h2 zero_le_two (abs_nonneg a)]
          rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at this
          rw [← hn]
          omega
        obtain ⟨s, x, y, hs, hd, hx, hxy, hy⟩ := ih _ hlt c' b' a (by linear_combination h') rfl
        refine ⟨s, (x.2 + m * x.1, x.1), (y.2 + m * y.1, y.1), hs, by linear_combination hd,
          ?_, ?_, ?_⟩
        · rw [← hx, ← hB, ← hC]; ring
        · rw [← hxy, ← hB, ← hC]; ring
        · rw [← hy, ← hB, ← hC]; ring

/-- A form of discriminant `1 - 4 e` takes, up to one sign, the value and pairing of any other
on some basis. -/
private theorem exists_basis_formValue {e : ℤ} (he : e = 1 ∨ e = -1) (a b c a' b' c' : ℤ)
    (h : b ^ 2 - 4 * a * c = 1 - 4 * e) (h' : b' ^ 2 - 4 * a' * c' = 1 - 4 * e) :
    ∃ (s : ℤ) (v w : ℤ × ℤ), s * s = 1 ∧
      (v.1 * w.2 - v.2 * w.1) * (v.1 * w.2 - v.2 * w.1) = 1 ∧
      formValue a b c v = s * a' ∧ formPairing a b c v w = s * b' := by
  obtain ⟨s, x, y, hs, hd, hx, hxy, hy⟩ := exists_normalForm he a b c h
  obtain ⟨t, z, u, ht, hd', hz, hzu, hu⟩ := exists_normalForm he a' b' c' h'
  set d := z.1 * u.2 - z.2 * u.1 with hdd
  refine ⟨s * t, (u.2 * x.1 - z.2 * y.1, u.2 * x.2 - z.2 * y.2),
    (z.1 * y.1 - u.1 * x.1, z.1 * y.2 - u.1 * x.2), by linear_combination (t * t) * hs + ht,
    ?_, ?_, ?_⟩
  · linear_combination (d * d) * hd + hd'
  · simp only [formValue]
    linear_combination (u.2 ^ 2) * hx + (-(u.2 * z.2)) * hxy + (z.2 ^ 2) * hy -
      (s * t * u.2 ^ 2) * hz + (s * t * u.2 * z.2) * hzu - (s * t * z.2 ^ 2) * hu -
      (s * (u.2 ^ 2 - u.2 * z.2 + e * z.2 ^ 2)) * ht + (s * t * a') * hd'
  · simp only [formPairing]
    linear_combination (-(2 * u.2 * u.1)) * hx + (u.2 * z.1 + u.1 * z.2) * hxy +
      (-(2 * z.2 * z.1)) * hy + (s * t * (2 * u.2 * u.1)) * hz -
      (s * t * (u.2 * z.1 + u.1 * z.2)) * hzu + (s * t * (2 * z.2 * z.1)) * hu -
      (s * (-2 * u.2 * u.1 + (u.2 * z.1 + u.1 * z.2) - 2 * e * z.2 * z.1)) * ht +
      (s * t * b') * hd'

/-- **Every pair of type VII or VIII comes from two classes on the fibre.**  For a Seifert matrix
`(A B; C D)` of determinant `e = ±1` and a divisor `p > 0` of `k² + k + e` or of `k² - k + e`,
some classes `v`, `w` of determinant one have `|θ v v| = p` and `θ w v ≡ ±k^{±1}` modulo `p`. -/
theorem exists_classes_of_dvd {A B C D e : ℤ} (hBC : (B - C) ^ 2 = 1) (hdet : A * D - B * C = e)
    (he : e = 1 ∨ e = -1) {p k : ℤ} (hp : 0 < p)
    (hk : p ∣ k ^ 2 + k + e ∨ p ∣ k ^ 2 - k + e) :
    ∃ v w : ℤ × ℤ, v.1 * w.2 - v.2 * w.1 = 1 ∧ |seifertPairing A B C D v v| = p ∧
      (seifertPairing A B C D w v ≡ k [ZMOD p] ∨ seifertPairing A B C D w v ≡ -k [ZMOD p] ∨
        seifertPairing A B C D w v * k ≡ 1 [ZMOD p] ∨
        seifertPairing A B C D w v * k ≡ -1 [ZMOD p]) := by
  suffices key : ∀ k : ℤ, p ∣ k ^ 2 + k + e →
      ∃ v w : ℤ × ℤ, v.1 * w.2 - v.2 * w.1 = 1 ∧ |seifertPairing A B C D v v| = p ∧
        (seifertPairing A B C D w v ≡ k [ZMOD p] ∨ seifertPairing A B C D w v ≡ -k [ZMOD p] ∨
          seifertPairing A B C D w v * k ≡ 1 [ZMOD p] ∨
          seifertPairing A B C D w v * k ≡ -1 [ZMOD p]) by
    rcases hk with hk | hk
    · exact key k hk
    · obtain ⟨v, w, hd, hv, hw⟩ := key (-k) (by rwa [neg_sq, ← sub_eq_add_neg])
      refine ⟨v, w, hd, hv, ?_⟩
      rcases hw with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (by rwa [neg_neg] at h)
      · exact Or.inr (Or.inr (Or.inr (by simpa using h.neg)))
      · exact Or.inr (Or.inr (Or.inl (by simpa using h.neg)))
  rintro k ⟨r, hr⟩
  obtain ⟨s, v, w, hs, hd, hv, hvw⟩ := exists_basis_formValue he A (B + C) D p (2 * k + 1) r
    (by linear_combination hBC - 4 * hdet) (by linear_combination 4 * hr)
  set d := v.1 * w.2 - v.2 * w.1 with hdd
  simp only [formValue] at hv
  simp only [formPairing] at hvw
  refine ⟨v, (d * w.1, d * w.2), by linear_combination hd, ?_, ?_⟩
  · rw [show seifertPairing A B C D v v = s * p by
        simp only [seifertPairing]; linear_combination hv,
      abs_mul, abs_of_pos hp]
    rcases mul_self_eq_one_iff.1 hs with rfl | rfl <;> simp
  · set l := seifertPairing A B C D (d * w.1, d * w.2) v with hl
    have h2 : 2 * l = d * s * (2 * k + 1) - (B - C) := by
      rw [hl]
      simp only [seifertPairing]
      linear_combination d * hvw - (B - C) * hd
    have hη : B - C = 1 ∨ B - C = -1 := sq_eq_one_iff.1 hBC
    have hmod : p ∣ k * (k + 1) + e := ⟨r, by linear_combination hr⟩
    rcases mul_self_eq_one_iff.1 hd with hd1 | hd1 <;>
      rcases mul_self_eq_one_iff.1 hs with hs1 | hs1 <;> rcases hη with hη | hη <;>
      rw [hd1, hs1, hη] at h2
    all_goals
      rcases (show l = k ∨ l = -k ∨ l = k + 1 ∨ l = -(k + 1) by omega) with h | h | h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (Or.inl (by rw [h]))
      · obtain ⟨q, hq⟩ := hmod
        rcases he with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Int.modEq_iff_dvd.2 ⟨-q, by
              rw [h]; linear_combination -hq⟩)))
        · exact Or.inr (Or.inr (Or.inl (Int.modEq_iff_dvd.2 ⟨-q, by
              rw [h]; linear_combination -hq⟩)))
      · obtain ⟨q, hq⟩ := hmod
        rcases he with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl (Int.modEq_iff_dvd.2 ⟨q, by rw [h]; linear_combination hq⟩)))
        · exact Or.inr (Or.inr (Or.inr (Int.modEq_iff_dvd.2 ⟨q, by rw [h]; linear_combination hq⟩)))

end FloerLinks.Greene.Fibre
