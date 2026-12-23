/-
The form of an even row on the pyramid of the group of the Whitehead link: inequalities.
-/
import Canon.Lemmas.Hyperbolic.Whitehead.Pyramid

/-!
# The form of an even row on the pyramid

The pyramid over the unit square, outside the open half-ball of radius `1 / √2` centred at
`(1 + i) / 2`, is a Ford domain of the matrices of the Picard group whose lower left entry is
divisible by `1 + i`.  This file has the two inequalities behind this: for a row `(c, d)` of
Gaussian integers with `c` divisible by `1 + i` and `d` not, the form
`|c z + d|² + |c|² t²` is at least `1` on the pyramid, and where it is `1` (for `c ≠ 0`) the
point lies on the base hemisphere and the row is one of nine kinds.

Write `z = u + i v`.  On the pyramid `u² + v² + t² ≥ u + v`, so the form is at least an affine
function of `(u, v)` whose values at the corners `0`, `1`, `i`, `1 + i` of the unit square are
the norms of `d`, `c + d`, `i c + d`, `(1 + i) c + d`, Gaussian integers that are not
divisible by `1 + i`, hence of norm at least `1`.

* `Hyperbolic.Whitehead.one_le_rowForm`: the inequality.
* `Hyperbolic.Whitehead.rowForm_le_one_cases`: the cases of equality.
-/

open Matrix Complex

noncomputable section

namespace Hyperbolic.Whitehead

open UpperHalfSpace Picard

/-- The form of a row in real coordinates. -/
theorem rowForm_eq (c d : GaussianInt) (p : UpperHalfSpace) :
    rowForm p (c, d) =
      ((c.re : ℝ) ^ 2 + (c.im : ℝ) ^ 2) * (p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2) +
        2 * ((c.re : ℝ) * d.re + c.im * d.im) * p.z.re +
        2 * ((c.re : ℝ) * d.im - c.im * d.re) * p.z.im + ((d.re : ℝ) ^ 2 + (d.im : ℝ) ^ 2) := by
  unfold rowForm
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ← GaussianInt.intCast_re,
    ← GaussianInt.intCast_im]
  ring

/-- A Gaussian integer whose real and imaginary parts have an odd sum has norm at least `1`. -/
theorem one_le_sq_add_sq {a b : ℤ} (h : ¬ 2 ∣ a + b) : (1 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
  have h1 : (1 : ℤ) ≤ a ^ 2 + b ^ 2 := by
    by_contra hlt
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact h (by rw [ha, hb]; exact dvd_zero _)
  exact_mod_cast h1

/-- The decomposition of the form of a row on the unit square: a multiple of the defect of the
point from the base hemisphere, and the values `|d|²`, `|c + d|²`, `|i c + d|²`,
`|(1 + i) c + d|²` at the four corners with the weights of the point in the square. -/
theorem rowForm_sub_one (c d : GaussianInt) (p : UpperHalfSpace) :
    rowForm p (c, d) - 1 =
      ((c.re : ℝ) ^ 2 + (c.im : ℝ) ^ 2) *
          (p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 - (p.z.re + p.z.im)) +
        (1 - p.z.re) * (1 - p.z.im) * ((d.re : ℝ) ^ 2 + (d.im : ℝ) ^ 2 - 1) +
        p.z.re * (1 - p.z.im) *
          (((c.re + d.re : ℤ) : ℝ) ^ 2 + ((c.im + d.im : ℤ) : ℝ) ^ 2 - 1) +
        (1 - p.z.re) * p.z.im *
          (((d.re - c.im : ℤ) : ℝ) ^ 2 + ((d.im + c.re : ℤ) : ℝ) ^ 2 - 1) +
        p.z.re * p.z.im *
          (((c.re - c.im + d.re : ℤ) : ℝ) ^ 2 + ((c.re + c.im + d.im : ℤ) : ℝ) ^ 2 - 1) := by
  rw [rowForm_eq]
  push_cast
  ring

/-- (FORD-1) The form of an even row is at least `1` on the pyramid. -/
theorem one_le_rowForm {c d : GaussianInt} (hc : 2 ∣ c.re + c.im) (hd : ¬ 2 ∣ d.re + d.im)
    {p : UpperHalfSpace} (hp : p ∈ pyramid) : 1 ≤ rowForm p (c, d) := by
  obtain ⟨hu0, hu1, hv0, hv1, hb⟩ := hp
  rw [normSq_apply] at hb
  have h00 := one_le_sq_add_sq hd
  have h10 : (1 : ℝ) ≤ ((c.re + d.re : ℤ) : ℝ) ^ 2 + ((c.im + d.im : ℤ) : ℝ) ^ 2 :=
    one_le_sq_add_sq (by omega)
  have h01 : (1 : ℝ) ≤ ((d.re - c.im : ℤ) : ℝ) ^ 2 + ((d.im + c.re : ℤ) : ℝ) ^ 2 :=
    one_le_sq_add_sq (by omega)
  have h11 : (1 : ℝ) ≤ ((c.re - c.im + d.re : ℤ) : ℝ) ^ 2 +
      ((c.re + c.im + d.im : ℤ) : ℝ) ^ 2 := one_le_sq_add_sq (by omega)
  have hn : (0 : ℝ) ≤ (c.re : ℝ) ^ 2 + (c.im : ℝ) ^ 2 := by positivity
  have key := rowForm_sub_one c d p
  have t0 := mul_nonneg hn (by linarith : (0 : ℝ) ≤ p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 -
    (p.z.re + p.z.im))
  have t1 := mul_nonneg (mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hv1)) (sub_nonneg.2 h00)
  have t2 := mul_nonneg (mul_nonneg hu0 (sub_nonneg.2 hv1)) (sub_nonneg.2 h10)
  have t3 := mul_nonneg (mul_nonneg (sub_nonneg.2 hu1) hv0) (sub_nonneg.2 h01)
  have t4 := mul_nonneg (mul_nonneg hu0 hv0) (sub_nonneg.2 h11)
  linarith

/-- Two different Gaussian integers `a + b i` and `e + f i` of norm `1`: their difference is
`-2`, `-1 + i` or `-1 - i` times the first. -/
theorem unit_pair_cases {a b e f : ℤ} (h1 : a ^ 2 + b ^ 2 = 1) (h2 : e ^ 2 + f ^ 2 = 1)
    (hne : ¬ (e = a ∧ f = b)) :
    (e - a = -2 * a ∧ f - b = -2 * b) ∨ (e - a = -a - b ∧ f - b = a - b) ∨
      (e - a = -a + b ∧ f - b = -a - b) := by
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have ha2 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg a]
  have hb2 : -1 ≤ b := by nlinarith [sq_nonneg a]
  have he1 : e ≤ 1 := by nlinarith [sq_nonneg f]
  have he2 : -1 ≤ e := by nlinarith [sq_nonneg f]
  have hf1 : f ≤ 1 := by nlinarith [sq_nonneg e]
  have hf2 : -1 ≤ f := by nlinarith [sq_nonneg e]
  interval_cases a <;> interval_cases b <;> simp at h1 <;>
    interval_cases e <;> interval_cases f <;> simp at h2 hne ⊢

/-- Twice a Gaussian integer is a multiple of another one, in coordinates. -/
theorem two_mul_eq_mk_mul {c d : GaussianInt} {a b : ℤ} (h1 : 2 * d.re = a * c.re - b * c.im)
    (h2 : 2 * d.im = a * c.im + b * c.re) : 2 * d = ⟨a, b⟩ * c := by
  refine Zsqrtd.ext ?_ ?_
  · simp only [Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat,
      Nat.cast_ofNat]
    linarith
  · simp only [Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat,
      Nat.cast_ofNat]
    linarith

/-- Twice a Gaussian integer is minus a multiple of another one, in coordinates. -/
theorem two_mul_eq_neg_mk_mul {c d : GaussianInt} {a b : ℤ}
    (h1 : 2 * d.re = -(a * c.re - b * c.im)) (h2 : 2 * d.im = -(a * c.im + b * c.re)) :
    2 * d = -(⟨a, b⟩ * c) := by
  refine Zsqrtd.ext ?_ ?_
  · simp only [Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat,
      Nat.cast_ofNat]
    linarith
  · simp only [Zsqrtd.im_mul, Zsqrtd.im_neg, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat,
      Nat.cast_ofNat]
    linarith

/-- Twice a Gaussian integer is minus another one, in coordinates. -/
theorem two_mul_eq_neg {c d : GaussianInt} (h1 : 2 * d.re = -c.re) (h2 : 2 * d.im = -c.im) :
    2 * d = -c := by
  refine Zsqrtd.ext ?_ ?_
  · simp only [Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat,
      Nat.cast_ofNat]
    linarith
  · simp only [Zsqrtd.im_mul, Zsqrtd.im_neg, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat,
      Nat.cast_ofNat]
    linarith

/-- The norm of a Gaussian integer in coordinates. -/
theorem norm_eq_sq_add_sq (c : GaussianInt) : c.norm = c.re ^ 2 + c.im ^ 2 := by
  rw [Zsqrtd.norm_def]
  ring

/-- (FORD-2) Where the form of an even row with `c ≠ 0` is `1` on the pyramid: on the base
hemisphere, and the centre `-d / c` of the row is `(1 + i) / 2`, or the centre of a
neighbouring square (the point is then on the common wall), or the midpoint of an edge of the
square (then `|c|² = 4` and the point is on the wall over that edge). -/
theorem rowForm_le_one_cases {c d : GaussianInt} (hc : 2 ∣ c.re + c.im)
    (hd : ¬ 2 ∣ d.re + d.im) (hc0 : c ≠ 0) {p : UpperHalfSpace} (hp : p ∈ pyramid)
    (h : rowForm p (c, d) ≤ 1) :
    p.z.re + p.z.im = normSq p.z + p.t ^ 2 ∧
      (2 * d = -(⟨1, 1⟩ * c) ∨
        (p.z.re = 0 ∧ 2 * d = ⟨1, -1⟩ * c) ∨
        (p.z.re = 1 ∧ 2 * d = -(⟨3, 1⟩ * c)) ∨
        (p.z.im = 0 ∧ 2 * d = -(⟨1, -1⟩ * c)) ∨
        (p.z.im = 1 ∧ 2 * d = -(⟨1, 3⟩ * c)) ∨
        (c.norm = 4 ∧ p.z.re = 0 ∧ 2 * d = -(⟨0, 1⟩ * c)) ∨
        (c.norm = 4 ∧ p.z.re = 1 ∧ 2 * d = -(⟨2, 1⟩ * c)) ∨
        (c.norm = 4 ∧ p.z.im = 0 ∧ 2 * d = -c) ∨
        (c.norm = 4 ∧ p.z.im = 1 ∧ 2 * d = -(⟨1, 2⟩ * c))) := by
  have hp' := hp
  obtain ⟨hu0, hu1, hv0, hv1, hb⟩ := hp'
  rw [normSq_apply] at hb ⊢
  have h00 := one_le_sq_add_sq hd
  have h10 : (1 : ℝ) ≤ ((c.re + d.re : ℤ) : ℝ) ^ 2 + ((c.im + d.im : ℤ) : ℝ) ^ 2 :=
    one_le_sq_add_sq (by omega)
  have h01 : (1 : ℝ) ≤ ((d.re - c.im : ℤ) : ℝ) ^ 2 + ((d.im + c.re : ℤ) : ℝ) ^ 2 :=
    one_le_sq_add_sq (by omega)
  have h11 : (1 : ℝ) ≤ ((c.re - c.im + d.re : ℤ) : ℝ) ^ 2 +
      ((c.re + c.im + d.im : ℤ) : ℝ) ^ 2 := one_le_sq_add_sq (by omega)
  -- the norm of `c` is positive
  have hnz : c.re ^ 2 + c.im ^ 2 ≠ 0 := by
    intro h0
    apply hc0
    have hr : c.re = 0 := by nlinarith [sq_nonneg c.re, sq_nonneg c.im]
    have hi : c.im = 0 := by nlinarith [sq_nonneg c.re, sq_nonneg c.im]
    exact Zsqrtd.ext hr hi
  have hn : (0 : ℝ) < (c.re : ℝ) ^ 2 + (c.im : ℝ) ^ 2 := by
    have h1 : (0 : ℤ) < c.re ^ 2 + c.im ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hnz)
    exact_mod_cast h1
  have key := rowForm_sub_one c d p
  have t0 := mul_nonneg hn.le (by linarith : (0 : ℝ) ≤ p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 -
    (p.z.re + p.z.im))
  have t1 := mul_nonneg (mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hv1)) (sub_nonneg.2 h00)
  have t2 := mul_nonneg (mul_nonneg hu0 (sub_nonneg.2 hv1)) (sub_nonneg.2 h10)
  have t3 := mul_nonneg (mul_nonneg (sub_nonneg.2 hu1) hv0) (sub_nonneg.2 h01)
  have t4 := mul_nonneg (mul_nonneg hu0 hv0) (sub_nonneg.2 h11)
  -- every term of the decomposition vanishes
  have e0 : ((c.re : ℝ) ^ 2 + (c.im : ℝ) ^ 2) *
      (p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 - (p.z.re + p.z.im)) = 0 := by linarith
  have e1 : (1 - p.z.re) * (1 - p.z.im) * ((d.re : ℝ) ^ 2 + (d.im : ℝ) ^ 2 - 1) = 0 := by
    linarith
  have e2 : p.z.re * (1 - p.z.im) *
      (((c.re + d.re : ℤ) : ℝ) ^ 2 + ((c.im + d.im : ℤ) : ℝ) ^ 2 - 1) = 0 := by linarith
  have e3 : (1 - p.z.re) * p.z.im *
      (((d.re - c.im : ℤ) : ℝ) ^ 2 + ((d.im + c.re : ℤ) : ℝ) ^ 2 - 1) = 0 := by linarith
  have e4 : p.z.re * p.z.im *
      (((c.re - c.im + d.re : ℤ) : ℝ) ^ 2 + ((c.re + c.im + d.im : ℤ) : ℝ) ^ 2 - 1) = 0 := by
    linarith
  -- the point lies on the base hemisphere
  have hbase : p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 - (p.z.re + p.z.im) = 0 :=
    (mul_eq_zero.1 e0).resolve_left hn.ne'
  have hs : 0 < p.t ^ 2 := pow_pos p.t_pos 2
  refine ⟨by linarith, ?_⟩
  -- the values at the corners, as equations between integers
  have c00 : (1 - p.z.re) * (1 - p.z.im) ≠ 0 → d.re ^ 2 + d.im ^ 2 = 1 := by
    intro hw
    have h1 := (mul_eq_zero.1 e1).resolve_left hw
    have h2 : ((d.re ^ 2 + d.im ^ 2 : ℤ) : ℝ) = 1 := by push_cast; linarith
    exact_mod_cast h2
  have c10 : p.z.re * (1 - p.z.im) ≠ 0 → (c.re + d.re) ^ 2 + (c.im + d.im) ^ 2 = 1 := by
    intro hw
    have h1 := (mul_eq_zero.1 e2).resolve_left hw
    have h2 : (((c.re + d.re) ^ 2 + (c.im + d.im) ^ 2 : ℤ) : ℝ) = 1 := by
      push_cast at h1 ⊢; linarith
    exact_mod_cast h2
  have c01 : (1 - p.z.re) * p.z.im ≠ 0 → (d.re - c.im) ^ 2 + (d.im + c.re) ^ 2 = 1 := by
    intro hw
    have h1 := (mul_eq_zero.1 e3).resolve_left hw
    have h2 : (((d.re - c.im) ^ 2 + (d.im + c.re) ^ 2 : ℤ) : ℝ) = 1 := by
      push_cast at h1 ⊢; linarith
    exact_mod_cast h2
  have c11 : p.z.re * p.z.im ≠ 0 →
      (c.re - c.im + d.re) ^ 2 + (c.re + c.im + d.im) ^ 2 = 1 := by
    intro hw
    have h1 := (mul_eq_zero.1 e4).resolve_left hw
    have h2 : (((c.re - c.im + d.re) ^ 2 + (c.re + c.im + d.im) ^ 2 : ℤ) : ℝ) = 1 := by
      push_cast at h1 ⊢; linarith
    exact_mod_cast h2
  rcases hu0.eq_or_lt with hu | hu
  · rcases hv0.eq_or_lt with hv | hv
    · -- the corner `0`
      exfalso
      rw [← hu, ← hv] at hbase
      linarith only [hbase, hs]
    · rcases hv1.eq_or_lt with hv' | hv'
      · -- the corner `i`
        exfalso
        rw [← hu, hv'] at hbase
        linarith only [hbase, hs]
      · -- the edge from `0` to `i`
        have hA := c00 (by rw [← hu]; exact mul_ne_zero (by norm_num) (by linarith))
        have hB := c01 (by rw [← hu]; exact mul_ne_zero (by norm_num) hv.ne')
        have hne : ¬ (d.re - c.im = d.re ∧ d.im + c.re = d.im) := by
          rintro ⟨h1, h2⟩
          exact hnz (by rw [show c.re = 0 by omega, show c.im = 0 by omega]; rfl)
        rcases unit_pair_cases hA hB hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, hu.symm, ?_⟩)))))
          · rw [norm_eq_sq_add_sq, show c.re = -2 * d.im by omega, show c.im = 2 * d.re by omega]
            linear_combination 4 * hA
          · exact two_mul_eq_neg_mk_mul (by omega) (by omega)
        · exact Or.inr (Or.inl ⟨hu.symm, two_mul_eq_mk_mul (by omega) (by omega)⟩)
        · exact Or.inl (two_mul_eq_neg_mk_mul (by omega) (by omega))
  · rcases hu1.eq_or_lt with hu' | hu'
    · rcases hv0.eq_or_lt with hv | hv
      · -- the corner `1`
        exfalso
        rw [hu', ← hv] at hbase
        linarith only [hbase, hs]
      · rcases hv1.eq_or_lt with hv' | hv'
        · -- the corner `1 + i`
          exfalso
          rw [hu', hv'] at hbase
          linarith only [hbase, hs]
        · -- the edge from `1` to `1 + i`
          have hA := c10 (by rw [hu']; exact mul_ne_zero (by norm_num) (by linarith))
          have hB := c11 (by rw [hu']; exact mul_ne_zero (by norm_num) hv.ne')
          have hne : ¬ (c.re - c.im + d.re = c.re + d.re ∧ c.re + c.im + d.im = c.im + d.im) := by
            rintro ⟨h1, h2⟩
            exact hnz (by rw [show c.re = 0 by omega, show c.im = 0 by omega]; rfl)
          rcases unit_pair_cases hA hB hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, hu', ?_⟩))))))
            · have e1 : c.re = -2 * (c.im + d.im) := by omega
              have e2 : c.im = 2 * (c.re + d.re) := by omega
              rw [norm_eq_sq_add_sq]
              linear_combination 4 * hA + (c.re - 2 * (c.im + d.im)) * e1 +
                (c.im + 2 * (c.re + d.re)) * e2
            · exact two_mul_eq_neg_mk_mul (by omega) (by omega)
          · exact Or.inl (two_mul_eq_neg_mk_mul (by omega) (by omega))
          · exact Or.inr (Or.inr (Or.inl ⟨hu', two_mul_eq_neg_mk_mul (by omega) (by omega)⟩))
    · rcases hv0.eq_or_lt with hv | hv
      · -- the edge from `0` to `1`
        have hA := c00 (by rw [← hv]; exact mul_ne_zero (by linarith) (by norm_num))
        have hB := c10 (by rw [← hv]; exact mul_ne_zero hu.ne' (by norm_num))
        have hne : ¬ (c.re + d.re = d.re ∧ c.im + d.im = d.im) := by
          rintro ⟨h1, h2⟩
          exact hnz (by rw [show c.re = 0 by omega, show c.im = 0 by omega]; rfl)
        rcases unit_pair_cases hA hB hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨?_, hv.symm, ?_⟩)))))))
          · rw [norm_eq_sq_add_sq, show c.re = -2 * d.re by omega, show c.im = -2 * d.im by omega]
            linear_combination 4 * hA
          · exact two_mul_eq_neg (by omega) (by omega)
        · exact Or.inl (two_mul_eq_neg_mk_mul (by omega) (by omega))
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hv.symm, two_mul_eq_neg_mk_mul (by omega) (by omega)⟩)))
      · rcases hv1.eq_or_lt with hv' | hv'
        · -- the edge from `i` to `1 + i`
          have hA := c01 (by rw [hv']; exact mul_ne_zero (by linarith) (by norm_num))
          have hB := c11 (by rw [hv']; exact mul_ne_zero hu.ne' (by norm_num))
          have hne : ¬ (c.re - c.im + d.re = d.re - c.im ∧ c.re + c.im + d.im = d.im + c.re) := by
            rintro ⟨h1, h2⟩
            exact hnz (by rw [show c.re = 0 by omega, show c.im = 0 by omega]; rfl)
          rcases unit_pair_cases hA hB hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨?_, hv', ?_⟩)))))))
            · have e1 : c.re = -2 * (d.re - c.im) := by omega
              have e2 : c.im = -2 * (d.im + c.re) := by omega
              rw [norm_eq_sq_add_sq]
              linear_combination 4 * hA + (c.re - 2 * (d.re - c.im)) * e1 +
                (c.im - 2 * (d.im + c.re)) * e2
            · exact two_mul_eq_neg_mk_mul (by omega) (by omega)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hv', two_mul_eq_neg_mk_mul (by omega) (by omega)⟩))))
          · exact Or.inl (two_mul_eq_neg_mk_mul (by omega) (by omega))
        · -- the interior of the square: all four corners have the value `1`
          have hA := c00 (mul_ne_zero (by linarith) (by linarith))
          have hB := c10 (mul_ne_zero hu.ne' (by linarith))
          have hC := c01 (mul_ne_zero (by linarith) hv.ne')
          have h1 : c.re ^ 2 + c.im ^ 2 + 2 * (c.re * d.re + c.im * d.im) = 0 := by
            linear_combination hB - hA
          have h2 : c.re ^ 2 + c.im ^ 2 + 2 * (c.re * d.im - c.im * d.re) = 0 := by
            linear_combination hC - hA
          have h3 : (c.re ^ 2 + c.im ^ 2) * (2 * d.re + c.re - c.im) = 0 := by
            linear_combination c.re * h1 - c.im * h2
          have h4 : (c.re ^ 2 + c.im ^ 2) * (2 * d.im + c.re + c.im) = 0 := by
            linear_combination c.im * h1 + c.re * h2
          have h5 := (mul_eq_zero.1 h3).resolve_left hnz
          have h6 := (mul_eq_zero.1 h4).resolve_left hnz
          exact Or.inl (two_mul_eq_neg_mk_mul (by omega) (by omega))

end Hyperbolic.Whitehead

end
