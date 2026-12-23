/-
The matrices of the Whitehead link group among the even matrices of the Picard group.
-/
import Canon.Lemmas.Hyperbolic.Whitehead.Pyramid

/-!
# The Whitehead matrices among the even matrices

The matrices of the Picard group `SL(2, ℤ[i])` whose lower left entry is divisible by `1 + i`,
the *even* matrices, form a subgroup.  The congruences `Hyperbolic.Whitehead.Cong` single out
the matrices of the group of the Whitehead link and their opposites; these have index four among
the even matrices, with the four matrices `Hyperbolic.Whitehead.sheet` as representatives of
the cosets.

* `Hyperbolic.Whitehead.cong_iff_mem`: a matrix satisfies the congruences exactly when it or
  its opposite lies in `matGroup`; `Cong.mul`, `Cong.inv`.
* `Hyperbolic.Whitehead.IsEven.mul`, `IsEven.inv`, `IsEven.neg`, `isEven_of_cong`,
  `IsEven.not_dvd`: the even matrices.
* `Hyperbolic.Whitehead.exists_cong_sheet_mul`, `eq_of_cong_sheet_mul_inv`: the four cosets.
* `Hyperbolic.Whitehead.cong_pairing`, `exists_sheet_mul_turn`, `exists_sheet_mul_transl`: the
  face pairings lie in the group, a half-turn move changes the sheet only, and a translation
  move between suitable sheets is a face pairing or the inverse of one.
-/

open Matrix

noncomputable section

namespace Hyperbolic.Whitehead

open Picard

/-! ### The congruences and the group -/

/-- The entries of the opposite of a matrix of the Picard group. -/
theorem neg_apply (g : SpecialLinearGroup (Fin 2) GaussianInt) (a b : Fin 2) :
    (-g : SpecialLinearGroup (Fin 2) GaussianInt) a b = -g a b := by
  rw [SpecialLinearGroup.coe_neg, Matrix.neg_apply]

/-- The opposite of a matrix that satisfies the congruences satisfies them. -/
theorem cong_neg_of {g : SpecialLinearGroup (Fin 2) GaussianInt} (hg : Cong g) : Cong (-g) := by
  obtain ⟨h0, h1, h2⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · rw [neg_apply, Zsqrtd.re_neg, Zsqrtd.im_neg, ← neg_add]
    exact (dvd_neg).2 h0
  · rw [neg_apply, neg_apply, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_neg, Zsqrtd.im_neg]
    have e : -(g 0 0).re * -(g 0 1).im + -(g 0 0).im * (-(g 0 1).re + 1) =
        (g 0 0).re * (g 0 1).im + (g 0 0).im * ((g 0 1).re + 1) - 2 * (g 0 0).im := by ring
    rw [e]
    exact dvd_sub h1 (dvd_mul_right 2 _)
  · rw [neg_apply, neg_apply, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_neg, Zsqrtd.im_neg]
    have e : -(g 0 0).re * (-(g 1 0).re + -(g 1 0).im) +
        -(g 0 0).im * (-(g 1 0).re - -(g 1 0).im + 2) =
        (g 0 0).re * ((g 1 0).re + (g 1 0).im) + (g 0 0).im * ((g 1 0).re - (g 1 0).im + 2) -
          4 * (g 0 0).im := by ring
    rw [e]
    exact dvd_sub h2 (dvd_mul_right 4 _)

/-- A matrix satisfies the congruences exactly when its opposite does. -/
theorem cong_neg {g : SpecialLinearGroup (Fin 2) GaussianInt} : Cong (-g) ↔ Cong g :=
  ⟨fun h => by simpa using cong_neg_of h, cong_neg_of⟩

/-- The product of a matrix of `matGroup` and a matrix that satisfies the congruences satisfies
them. -/
theorem cong_mul_of_mem {w g : SpecialLinearGroup (Fin 2) GaussianInt} (hw : w ∈ matGroup)
    (hg : Cong g) : Cong (w * g) := by
  have hA : (transl 1)⁻¹ = transl ((-1 : ℤ) : GaussianInt) := by
    apply Subtype.ext
    decide
  have hB : (lower ⟨-1, 1⟩)⁻¹ = lower (((-1 : ℤ) : GaussianInt) * ⟨-1, 1⟩) := by
    apply Subtype.ext
    decide
  induction hw using Subgroup.closure_induction_left with
  | one => rwa [one_mul]
  | mul_left x hx y _ ih =>
    rw [mul_assoc]
    rcases hx with rfl | rfl
    · have h := cong_transl_mul ih (Or.inl rfl)
      rwa [Int.cast_one] at h
    · have h := cong_lower_mul ih 1
      rwa [Int.cast_one, one_mul] at h
  | inv_mul_cancel x hx y _ ih =>
    rw [mul_assoc]
    rcases hx with rfl | rfl
    · rw [hA]
      exact cong_transl_mul ih (Or.inr rfl)
    · rw [hB]
      exact cong_lower_mul ih (-1)

/-- Among the twelve coset representatives only the first one, the identity matrix, or its
opposite satisfies the congruences. -/
theorem eq_zero_of_cong_rep {i : Fin 12} (h : Cong (rep i) ∨ Cong (-rep i)) : i = 0 := by
  have e : rep i * (rep 0)⁻¹ = rep i := by
    have h0 : rep 0 = 1 := rfl
    rw [h0, inv_one, mul_one]
  exact (eq_of_cong_rep_mul_inv 0 i (by rwa [e])).symm

/-- **The congruences characterise the group of the Whitehead link**: a matrix of the Picard
group satisfies them exactly when it or its opposite lies in `matGroup`. -/
theorem cong_iff_mem {g : SpecialLinearGroup (Fin 2) GaussianInt} :
    Cong g ↔ g ∈ matGroup ∨ -g ∈ matGroup := by
  constructor
  · intro hg
    obtain ⟨i, w, hw⟩ := exists_sameCoset_rep g
    have h1 : rep 0 = 1 := rfl
    rcases hw with hw | hw
    · have hr : Cong (rep i) := by
        have h := cong_mul_of_mem (inv_mem w.2) hg
        rwa [hw, inv_mul_cancel_left] at h
      rw [eq_zero_of_cong_rep (Or.inl hr), h1, mul_one] at hw
      exact Or.inl (hw ▸ w.2)
    · have hr : Cong (rep i) := by
        have h := cong_mul_of_mem (inv_mem w.2) (cong_neg_of hg)
        rwa [hw, neg_neg, inv_mul_cancel_left] at h
      rw [eq_zero_of_cong_rep (Or.inl hr), h1, mul_one] at hw
      refine Or.inr ?_
      rw [hw, neg_neg]
      exact w.2
  · rintro (h | h)
    · exact cong_of_mem_matGroup h
    · exact cong_neg.1 (cong_of_mem_matGroup h)

/-- The product of two matrices that satisfy the congruences satisfies them. -/
theorem Cong.mul {g h : SpecialLinearGroup (Fin 2) GaussianInt} (hg : Cong g) (hh : Cong h) :
    Cong (g * h) := by
  rcases cong_iff_mem.1 hg with hg | hg
  · exact cong_mul_of_mem hg hh
  · have h1 := cong_mul_of_mem hg hh
    rw [neg_mul] at h1
    exact cong_neg.1 h1

/-- The inverse of a matrix that satisfies the congruences satisfies them. -/
theorem Cong.inv {g : SpecialLinearGroup (Fin 2) GaussianInt} (hg : Cong g) : Cong g⁻¹ := by
  rcases cong_iff_mem.1 hg with hg | hg
  · exact cong_of_mem_matGroup (inv_mem hg)
  · have e : (-g)⁻¹ = -g⁻¹ := by
      rw [inv_eq_iff_eq_inv, eq_comm]
      exact inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, inv_mul_cancel])
    have h1 := cong_of_mem_matGroup (inv_mem hg)
    rw [e] at h1
    exact cong_neg.1 h1

/-! ### Even matrices -/

/-- The product of a Gaussian integer divisible by `1 + i` and a Gaussian integer is divisible
by `1 + i`. -/
theorem two_dvd_re_add_im_mul {x : GaussianInt} (hx : 2 ∣ x.re + x.im) (y : GaussianInt) :
    2 ∣ (x * y).re + (x * y).im := by
  obtain ⟨k, hk⟩ := hx
  refine ⟨k * (y.re + y.im) - x.im * y.im, ?_⟩
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul]
  linear_combination (y.re + y.im) * hk

/-- The product of two even matrices is even. -/
theorem IsEven.mul {g h : SpecialLinearGroup (Fin 2) GaussianInt} (hg : IsEven g)
    (hh : IsEven h) : IsEven (g * h) := by
  unfold IsEven at *
  rw [entry_mul, Zsqrtd.re_add, Zsqrtd.im_add]
  have h1 := two_dvd_re_add_im_mul hg (h 0 0)
  have h2 := two_dvd_re_add_im_mul hh (g 1 1)
  rw [mul_comm] at h2
  have e : (g 1 0 * h 0 0).re + (g 1 1 * h 1 0).re + ((g 1 0 * h 0 0).im + (g 1 1 * h 1 0).im) =
      (g 1 0 * h 0 0).re + (g 1 0 * h 0 0).im + ((g 1 1 * h 1 0).re + (g 1 1 * h 1 0).im) := by
    ring
  rw [e]
  exact dvd_add h1 h2

/-- The opposite of an even matrix is even. -/
theorem IsEven.neg {g : SpecialLinearGroup (Fin 2) GaussianInt} (hg : IsEven g) :
    IsEven (-g) := by
  unfold IsEven at *
  rw [neg_apply, Zsqrtd.re_neg, Zsqrtd.im_neg, ← neg_add]
  exact (dvd_neg).2 hg

/-- The inverse of an even matrix is even. -/
theorem IsEven.inv {g : SpecialLinearGroup (Fin 2) GaussianInt} (hg : IsEven g) :
    IsEven g⁻¹ := by
  unfold IsEven at *
  rw [(entry_inv_one g).1, Zsqrtd.re_neg, Zsqrtd.im_neg, ← neg_add]
  exact (dvd_neg).2 hg

/-- A matrix that satisfies the congruences is even. -/
theorem isEven_of_cong {g : SpecialLinearGroup (Fin 2) GaussianInt} (hg : Cong g) :
    IsEven g :=
  hg.1

/-- The lower right entry of an even matrix is not divisible by `1 + i`: otherwise the
determinant would be. -/
theorem IsEven.not_dvd {g : SpecialLinearGroup (Fin 2) GaussianInt} (hg : IsEven g) :
    ¬ 2 ∣ (g 1 1).re + (g 1 1).im := by
  rintro ⟨k, hk⟩
  obtain ⟨l, hl⟩ := hg
  obtain ⟨h1, h2⟩ := entry_det_re_im g
  have h3 : (1 : ℤ) = 2 * ((g 0 0).re * k + (g 0 0).im * (k - (g 1 1).im) - (g 0 1).re * l -
      (g 0 1).im * (l - (g 1 0).im)) := by
    linear_combination -h1 - h2 + ((g 0 0).re + (g 0 0).im) * hk -
      ((g 0 1).re + (g 0 1).im) * hl
  omega

/-! ### The tables -/

set_option maxRecDepth 100000 in
/-- The four sheets are even matrices. -/
theorem isEven_sheet : ∀ j : Fin 4, IsEven (sheet j) := by
  decide

set_option maxRecDepth 100000 in
/-- The six moves are even matrices. -/
theorem isEven_move : ∀ k : Fin 6, IsEven (move k) := by
  decide

set_option maxRecDepth 100000 in
/-- The four face pairings satisfy the congruences: they belong to the group of the Whitehead
link. -/
theorem cong_pairing : ∀ k : Fin 4, Cong (pairing k) := by
  decide

set_option maxRecDepth 100000 in
/-- Two different sheets lie in different cosets. -/
theorem eq_of_cong_sheet_mul_inv : ∀ {i j : Fin 4}, Cong (sheet i * (sheet j)⁻¹) → i = j := by
  decide

set_option maxRecDepth 100000 in
/-- A half-turn move changes the sheet and nothing else. -/
theorem exists_sheet_mul_turn : ∀ (j : Fin 4) (k : Fin 6), k = 4 ∨ k = 5 →
    ∃ j', sheet j' * move k = sheet j ∨ sheet j' * move k = -sheet j := by
  decide

set_option maxRecDepth 100000 in
/-- A translation move is a face pairing or the inverse of one between suitable sheets. -/
theorem exists_sheet_mul_transl : ∀ (j : Fin 4) (k : Fin 6), k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
    ∃ j' l, sheet j' * move k = pairing l * sheet j ∨
      sheet j' * move k = -(pairing l * sheet j) ∨
      pairing l * (sheet j' * move k) = sheet j ∨ pairing l * (sheet j' * move k) = -sheet j := by
  decide

set_option maxRecDepth 100000 in
/-- Each even one of the twelve coset representatives is, up to a matrix that satisfies the
congruences, the inverse of a sheet. -/
theorem exists_cong_sheet_mul_rep_inv : ∀ i : Fin 12, IsEven (rep i) →
    ∃ j, Cong (sheet j * (rep i)⁻¹) := by
  decide

/-- **The four sheets represent the cosets** of the matrices that satisfy the congruences among
the even matrices: every even matrix becomes one of them after multiplication by a sheet. -/
theorem exists_cong_sheet_mul {M : SpecialLinearGroup (Fin 2) GaussianInt} (hM : IsEven M) :
    ∃ j, Cong (sheet j * M) := by
  obtain ⟨i, w, hw⟩ := exists_sameCoset_rep M⁻¹
  have hwc : Cong (w : SpecialLinearGroup (Fin 2) GaussianInt) := cong_of_mem_matGroup w.2
  have hr : IsEven (rep i) := by
    rcases hw with hw | hw
    · have h := (isEven_of_cong hwc.inv).mul hM.inv
      rwa [hw, inv_mul_cancel_left] at h
    · have h := (isEven_of_cong hwc.inv).mul hM.inv.neg
      rwa [hw, neg_neg, inv_mul_cancel_left] at h
  obtain ⟨j, hj⟩ := exists_cong_sheet_mul_rep_inv i hr
  refine ⟨j, ?_⟩
  have hprod := hj.mul hwc.inv
  rcases hw with hw | hw
  · have e : M = (rep i)⁻¹ * (w : SpecialLinearGroup (Fin 2) GaussianInt)⁻¹ := by
      rw [← _root_.mul_inv_rev, ← hw, inv_inv]
    rw [e, ← mul_assoc]
    exact hprod
  · have e : M = -((rep i)⁻¹ * (w : SpecialLinearGroup (Fin 2) GaussianInt)⁻¹) := by
      have h1 : (-M)⁻¹ = (w : SpecialLinearGroup (Fin 2) GaussianInt) * rep i := by
        have e2 : (-M)⁻¹ = -M⁻¹ := by
          rw [inv_eq_iff_eq_inv, eq_comm]
          exact inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, inv_mul_cancel])
        rw [e2, hw, neg_neg]
      rw [← _root_.mul_inv_rev, ← h1, inv_inv, neg_neg]
    rw [e, mul_neg, ← mul_assoc]
    exact cong_neg.2 hprod

end Hyperbolic.Whitehead

end
