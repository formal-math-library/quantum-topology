/-
Basic properties of the root datum of a Lie superalgebra with non-degenerate Killing form.
-/
import Canon.Lemmas.LieSuper.Kac.RootDatum

/-!
# Basic properties of root data of Lie superalgebras

Let `D` be the root datum of a Lie superalgebra with a non-degenerate Killing form, over a
field of characteristic zero.  This file draws the first consequences of its axioms.

## Main statements

* `LieSuperalgebraB.SuperRootDatum.exists_int_even`, `exists_int_odd`: for an even root `e` and
  a root `b`, the number `n = 2 (b, e) / (e, e)` is an integer and `b - n e` is a root of the
  parity of `b`.
* `LieSuperalgebraB.SuperRootDatum.sub_mem_even_of_pos`, `sub_mem_odd_of_pos`: if `n > 0` then
  `b - e` is a root of the parity of `b`, or zero.
* `LieSuperalgebraB.SuperRootDatum.exists_int_isotropic`: for an odd root `a` of length zero and
  an even root `e`, the integer `2 (a, e) / (e, e)` lies between `-2` and `2`.
* `LieSuperalgebraB.SuperRootDatum.sub_mem_odd_of_form_eq`: if that integer is `2`, then `a - e`
  is an odd root of length `-(e, e)`, orthogonal to `e`.
-/

namespace LieSuperalgebraB

namespace SuperRootDatum

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
  (D : SuperRootDatum K V) {a b e : V}

/-- The integer `n` with `2 (b, e) = n (e, e)`, for an even root `e`, is unique. -/
theorem int_eq_of_mul_form_eq (he : e ∈ D.even) {m n : ℤ}
    (h : (m : K) * D.form e e = n * D.form e e) : m = n :=
  Int.cast_injective (mul_right_cancel₀ (D.form_self_ne_zero e he) h)

omit [CharZero K] in
/-- For even roots `e` and `b`, the number `n = 2 (b, e) / (e, e)` is an integer, and `b - n e`
is an even root. -/
theorem exists_int_even (he : e ∈ D.even) (hb : b ∈ D.even) :
    ∃ n : ℤ, 2 * D.form b e = n * D.form e e ∧ b - n • e ∈ D.even := by
  by_cases h1 : b = e
  · subst h1
    refine ⟨2, by push_cast; ring, ?_⟩
    rw [show b - (2 : ℤ) • b = -b by rw [two_smul]; abel]
    exact D.neg_mem_even b hb
  by_cases h2 : b = -e
  · subst h2
    refine ⟨-2, by rw [map_neg, LinearMap.neg_apply]; push_cast; ring, ?_⟩
    rwa [show -e - (-2 : ℤ) • e = e by rw [neg_smul, two_smul]; abel]
  obtain ⟨p, q, hpq, hval⟩ := D.string_even e he b hb h1 h2
  refine ⟨q - p, by push_cast; exact hval, ?_⟩
  have h3 := (hpq (p - q)).mpr ⟨by omega, by omega⟩
  rwa [show b + ((p : ℤ) - q) • e = b - ((q : ℤ) - p) • e by
    rw [sub_smul, sub_smul]; abel] at h3

omit [CharZero K] in
/-- For an even root `e` and an odd root `b`, the number `n = 2 (b, e) / (e, e)` is an integer,
and `b - n e` is an odd root. -/
theorem exists_int_odd (he : e ∈ D.even) (hb : b ∈ D.odd) :
    ∃ n : ℤ, 2 * D.form b e = n * D.form e e ∧ b - n • e ∈ D.odd := by
  obtain ⟨p, q, hpq, hval⟩ := D.string_odd e he b hb
  refine ⟨q - p, by push_cast; exact hval, ?_⟩
  have h3 := (hpq (p - q)).mpr ⟨by omega, by omega⟩
  rwa [show b + ((p : ℤ) - q) • e = b - ((q : ℤ) - p) • e by
    rw [sub_smul, sub_smul]; abel] at h3

/-- For even roots `e` and `b ≠ e` with `2 (b, e) / (e, e) > 0`, the difference `b - e` is an
even root. -/
theorem sub_mem_even_of_pos (he : e ∈ D.even) (hb : b ∈ D.even) (hne : b ≠ e) {n : ℤ}
    (hn : 2 * D.form b e = n * D.form e e) (hpos : 0 < n) : b - e ∈ D.even := by
  by_cases h2 : b = -e
  · subst h2
    have h3 : n = -2 := D.int_eq_of_mul_form_eq he (by
      rw [← hn, map_neg, LinearMap.neg_apply]
      push_cast
      ring)
    omega
  obtain ⟨p, q, hpq, hval⟩ := D.string_even e he b hb hne h2
  have h3 : n = q - p := D.int_eq_of_mul_form_eq he (by
    rw [← hn, hval]
    push_cast
    ring)
  have h4 := (hpq (-1)).mpr ⟨by omega, by omega⟩
  rwa [neg_smul, one_smul, ← sub_eq_add_neg] at h4

/-- For an even root `e` and an odd root `b` with `2 (b, e) / (e, e) > 0`, the difference
`b - e` is an odd root. -/
theorem sub_mem_odd_of_pos (he : e ∈ D.even) (hb : b ∈ D.odd) {n : ℤ}
    (hn : 2 * D.form b e = n * D.form e e) (hpos : 0 < n) : b - e ∈ D.odd := by
  obtain ⟨p, q, hpq, hval⟩ := D.string_odd e he b hb
  have h3 : n = q - p := D.int_eq_of_mul_form_eq he (by
    rw [← hn, hval]
    push_cast
    ring)
  have h4 := (hpq (-1)).mpr ⟨by omega, by omega⟩
  rwa [neg_smul, one_smul, ← sub_eq_add_neg] at h4

omit [CharZero K] in
/-- An odd root is not zero. -/
theorem ne_zero_of_mem_odd (ha : a ∈ D.odd) : a ≠ 0 := fun h => D.zero_notMem_odd (h ▸ ha)

omit [CharZero K] in
/-- An even root is not zero. -/
theorem ne_zero_of_mem_even (he : e ∈ D.even) : e ≠ 0 := fun h => D.zero_notMem_even (h ▸ he)

/-- For an odd root `a` of length zero and an even root `e`, the integer `2 (a, e) / (e, e)` is
at most `2`: otherwise `a - e` is an odd root of non-zero length, and `e` has no integer
pairing with the even root `2 (a - e)`. -/
theorem le_two_of_isotropic (ha : a ∈ D.odd) (haa : D.form a a = 0) (he : e ∈ D.even) {n : ℤ}
    (hn : 2 * D.form a e = n * D.form e e) : n ≤ 2 := by
  by_contra hcon
  have hn3 : 3 ≤ n := by omega
  have hee := D.form_self_ne_zero e he
  have hea : D.form e a = D.form a e := D.form_symm e a
  have hc := D.sub_mem_odd_of_pos he ha hn (by omega)
  have hcc : D.form (a - e) (a - e) = ((1 - n : ℤ) : K) * D.form e e := by
    simp only [map_sub, LinearMap.sub_apply, haa, hea]
    push_cast
    linear_combination -hn
  have hcc0 : D.form (a - e) (a - e) ≠ 0 := by
    rw [hcc]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) hee
  have hE := D.two_smul_mem_even (a - e) hc hcc0
  obtain ⟨m, hm, -⟩ := D.exists_int_even hE he
  have key : ((2 * (n - 2) : ℤ) : K) * D.form e e = ((4 * m * (1 - n) : ℤ) : K) * D.form e e := by
    have h1 : D.form e ((2 : K) • (a - e)) = ((n - 2 : ℤ) : K) * D.form e e := by
      simp only [map_smul, map_sub, hea, smul_eq_mul]
      push_cast
      linear_combination hn
    have h2 : D.form ((2 : K) • (a - e)) ((2 : K) • (a - e)) =
        4 * (((1 - n : ℤ) : K) * D.form e e) := by
      simp only [map_smul, LinearMap.smul_apply, hcc, smul_eq_mul]
      ring
    rw [h1, h2] at hm
    push_cast at hm ⊢
    linear_combination hm
  have h3 := D.int_eq_of_mul_form_eq he key
  rcases le_or_gt 0 m with h4 | h4
  · nlinarith [mul_nonneg h4 (by linarith : (0 : ℤ) ≤ n - 1)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ -m - 1) (by linarith : (0 : ℤ) ≤ n - 1)]

/-- For an odd root `a` of length zero and an even root `e`, the integer `2 (a, e) / (e, e)`
lies between `-2` and `2`. -/
theorem exists_int_isotropic (ha : a ∈ D.odd) (haa : D.form a a = 0) (he : e ∈ D.even) :
    ∃ n : ℤ, 2 * D.form a e = n * D.form e e ∧ -2 ≤ n ∧ n ≤ 2 := by
  obtain ⟨n, hn, -⟩ := D.exists_int_odd he ha
  refine ⟨n, hn, ?_, D.le_two_of_isotropic ha haa he hn⟩
  have h1 := D.le_two_of_isotropic ha haa (D.neg_mem_even e he) (n := -n) (by
    simp only [map_neg, LinearMap.neg_apply]
    push_cast
    linear_combination -hn)
  omega

/-- For an odd root `a` of length zero and an even root `e` with `2 (a, e) / (e, e) = 2`, the
difference `a - e` is an odd root of length `-(e, e)`, orthogonal to `e`. -/
theorem sub_mem_odd_of_form_eq (ha : a ∈ D.odd) (haa : D.form a a = 0) (he : e ∈ D.even)
    (h2 : D.form a e = D.form e e) :
    a - e ∈ D.odd ∧ D.form (a - e) (a - e) = -D.form e e ∧ D.form (a - e) e = 0 := by
  refine ⟨D.sub_mem_odd_of_pos he ha (n := 2) (by rw [h2]; push_cast; ring) (by norm_num), ?_,
    ?_⟩
  · simp only [map_sub, LinearMap.sub_apply, haa, D.form_symm e a, h2]
    ring
  · rw [map_sub, LinearMap.sub_apply, h2, sub_self]

end SuperRootDatum

end LieSuperalgebraB
