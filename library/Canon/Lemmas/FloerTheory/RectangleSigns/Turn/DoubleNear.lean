/-
The double turn near the two sides of a long neck.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleTurn
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The double turn at a long neck

Write `a = exp (-π H)` and `e` for the point of the half plane of `z`.  Where `a / e` is small the
double turn of the height `H`, moved down by `H`, is the triangle automorphism applied twice, and
where `e` is small it is the automorphism at the point moved down by `H`: the points, the
derivatives and the products of these with the derivative of the coordinate at the origin differ by
a multiple of `‖a / e‖` respectively `‖e‖`.

## Main results

* `FloerTheory.RectangleSigns.doubleTurn_near_lower`: below the middle of the neck.
* `FloerTheory.RectangleSigns.doubleTurn_near_upper`: above it.
-/

open Complex Set HeegaardFloer FloerAnalysis
open scoped Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {H : ℝ} {z w w' u : ℂ}

/-- Points of the open strip whose points of the half plane differ by a factor near one are
near. -/
theorem norm_sub_le_of_cornerExp_eq (hw : w ∈ complexStrip) (hw' : w' ∈ complexStrip)
    (hu : ‖u‖ ≤ 1 / 2) (h : cornerExp 0 w' = cornerExp 0 w * (1 + u)) : ‖w' - w‖ ≤ ‖u‖ := by
  have hexp : cexp (π * I * (w' - w)) = 1 + u := by
    rw [mul_sub, Complex.exp_sub, div_eq_iff (Complex.exp_ne_zero _)]
    simpa [cornerExp, mul_comm] using h
  have him : ((π : ℂ) * I * (w' - w)).im = π * (w'.re - w.re) := by simp
  have hlog : log (1 + u) = π * I * (w' - w) := by
    rw [← hexp, log_exp (by rw [him]; nlinarith [Real.pi_pos, hw'.1, hw.2])
      (by rw [him]; nlinarith [Real.pi_pos, hw'.2, hw.1])]
  have hle := norm_log_one_add_half_le_self hu
  rw [hlog, norm_mul, norm_mul, norm_real, norm_I, mul_one,
    Real.norm_of_nonneg Real.pi_pos.le] at hle
  nlinarith [Real.pi_gt_three, norm_nonneg (w' - w), norm_nonneg u]

/-- The automorphism of the triangle on the half plane. -/
theorem cornerExp_zero_cornerMap (hz : z ∈ complexStrip) :
    cornerExp 0 (cornerMap 0 z) = (1 - cornerExp 0 z)⁻¹ := by
  have hne := cornerExp_sub_one_ne_zero (c := 0) hz
  generalize hE : cornerExp 0 z = E at hne ⊢
  rw [cornerExp, cornerMap, hE, show (π : ℂ) * I * (1 + I / π * log (E - 1) - (0 : ℝ) * I) =
    π * I - log (E - 1) by
      field_simp
      push_cast
      linear_combination (log (E - 1)) * I_mul_I,
    Complex.exp_sub, exp_pi_mul_I, exp_log hne, ← neg_sub E 1, inv_neg, neg_div, one_div]

/-- The point of the half plane of a moved point. -/
theorem cornerExp_zero_sub_mul_I (c : ℝ) (z : ℂ) :
    cornerExp 0 (z - c * I) = cornerExp c z := by
  simp [cornerExp]

/-- **The derivative of the double turn.** -/
theorem doubleDeriv_eq (hH : 0 < H) (hz : z ∈ complexStrip) :
    doubleDeriv H z = cornerExp H z * (1 - (Real.exp (-(π * H)) : ℂ)) /
      ((1 - cornerExp H z) * (1 - cornerExp 0 z)) := by
  have hd : (Real.exp (π * dualHeight H) : ℂ) = (1 - (Real.exp (-(π * H)) : ℂ))⁻¹ := by
    have h := Real.exp_neg (π * dualHeight H)
    rw [exp_neg_dualHeight hH] at h
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_inv, h, inv_inv]
  have ha : (1 : ℂ) - (Real.exp (-(π * H)) : ℂ) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]
    linarith [exp_neg_pi_mul_lt_one hH]
  have hE := cornerExp_sub_one_ne_zero (c := H) hz
  have he := cornerExp_sub_one_ne_zero (c := 0) hz
  have h0 : cornerExp H z ≠ 0 := Complex.exp_ne_zero _
  have heE : cornerExp 0 z = (Real.exp (-(π * H)) : ℂ) * cornerExp H z := by
    rw [cornerExp_eq_mul H z, ← mul_assoc, ← ofReal_mul, ← Real.exp_add]
    simp
  rw [doubleDeriv, turnDeriv, turnDeriv, cornerDeriv, cornerDeriv,
    cornerExp_eq_mul (dualHeight H), cornerExp_zero_turnStrip (sub_ne_zero.1 hE), hd, heE]
  rw [heE] at he
  generalize (Real.exp (-(π * H)) : ℂ) = a at ha he ⊢
  generalize cornerExp H z = E at hE he h0 ⊢
  have h1 : (1 : ℂ) - E ≠ 0 := fun h => hE (by linear_combination -h)
  have h2 : (1 : ℂ) - a * E ≠ 0 := fun h => he (by linear_combination -h)
  rw [show 1 - (1 - a)⁻¹ * (1 - E⁻¹) = (1 - a * E) / (E * (1 - a)) by
    field_simp
    ring]
  field_simp
  ring

/-- An inverse near one is near one. -/
theorem norm_inv_one_sub_sub_one_le {q : ℂ} (hq : ‖q‖ ≤ 1 / 2) :
    ‖(1 - q)⁻¹ - 1‖ ≤ 2 * ‖q‖ ∧ ‖q / (1 - q)‖ ≤ 2 * ‖q‖ := by
  have h1 : 1 / 2 ≤ ‖1 - q‖ := by
    have := norm_sub_norm_le (1 : ℂ) q
    rw [norm_one] at this
    linarith
  have hne : 1 - q ≠ 0 := norm_pos_iff.1 (by linarith)
  have h2 : ‖q / (1 - q)‖ ≤ 2 * ‖q‖ := by
    rw [norm_div, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg q]
  refine ⟨?_, h2⟩
  rwa [show (1 - q)⁻¹ - 1 = q / (1 - q) by field_simp; ring]

/-- **The double turn below the middle of a long neck.** -/
theorem doubleTurn_near_lower (hH : 0 < H) (hz : z ∈ complexStrip)
    (hq : ‖(Real.exp (-(π * H)) : ℂ) / cornerExp 0 z‖ ≤ 1 / 2) :
    let q := (Real.exp (-(π * H)) : ℂ) / cornerExp 0 z
    let w := cornerMap 0 (cornerMap 0 z)
    let d := cornerDeriv 0 (cornerMap 0 z) * cornerDeriv 0 z
    ‖doubleTurn H z - H * I - w‖ ≤ 2 * ‖q‖ ∧ ‖doubleDeriv H z - d‖ ≤ 2 * ‖q‖ ∧
      ‖cornerDeriv 0 (doubleTurn H z - H * I) * doubleDeriv H z - 1‖ ≤ 2 * ‖q‖ ∧
      cornerDeriv 0 w * d = 1 ∧ d = -(1 + cornerDeriv 0 z) := by
  intro q w d
  set e := cornerExp 0 z with he
  set a := (Real.exp (-(π * H)) : ℂ) with ha
  have hqae : q = a / e := rfl
  have hz₁ := mapsTo_cornerMap (c := 0) hz
  have hz₂ := mapsTo_cornerMap (c := 0) hz₁
  have h0 : e ≠ 0 := Complex.exp_ne_zero _
  have ha0 : a ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have he1 : 1 - e ≠ 0 := fun h =>
    cornerExp_sub_one_ne_zero (c := 0) hz (by rw [← he]; linear_combination -h)
  have ha1 : (1 : ℂ) - a ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]
    linarith [exp_neg_pi_mul_lt_one hH]
  obtain ⟨hn₁, hn₂⟩ := norm_inv_one_sub_sub_one_le hq
  have hq1 : 1 - q ≠ 0 := fun h => by
    have e1 : a / e = 1 := by rw [← hqae]; linear_combination -h
    rw [e1, norm_one] at hq
    norm_num at hq
  have hea : e - a ≠ 0 := by
    rw [show e - a = e * (1 - q) by rw [hqae]; field_simp]
    exact mul_ne_zero h0 hq1
  have hae : a - e ≠ 0 := fun h => hea (by linear_combination -h)
  have hE : cornerExp H z = e / a := by
    rw [cornerExp_eq_mul H z, eq_div_iff ha0, mul_right_comm, ← ofReal_mul, ← Real.exp_add]
    simp [he]
  have hT : doubleTurn H z - H * I ∈ complexStrip := sub_mul_I_mem (mapsTo_doubleTurn hz) H
  have hwT : cornerExp 0 (doubleTurn H z - H * I) = (e - 1) / (e - a) := by
    rw [cornerExp_zero_sub_mul_I, cornerExp_eq_mul, cornerExp_zero_doubleTurn hH hz]
    rw [← mul_div_assoc, ← mul_assoc, ← ofReal_mul, ← Real.exp_add]
    simp [ha, he]
  have hw : cornerExp 0 w = (e - 1) / e := by
    rw [cornerExp_zero_cornerMap hz₁, cornerExp_zero_cornerMap hz, ← he,
      show 1 - (1 - e)⁻¹ = -e / (1 - e) by field_simp; ring, inv_div, div_neg, ← neg_div, neg_sub]
  have hd : d = (e - 1)⁻¹ := by
    have h1 : e - 1 ≠ 0 := fun h => he1 (by linear_combination -h)
    simp only [d, cornerDeriv]
    rw [cornerExp_zero_cornerMap hz, ← he,
      show 1 - (1 - e)⁻¹ = -e / (1 - e) by field_simp; ring]
    field_simp
    ring
  have hD : doubleDeriv H z = e * (1 - a) / ((a - e) * (1 - e)) := by
    rw [doubleDeriv_eq hH hz, hE, ← he]
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_sub_rev]
    refine (norm_sub_le_of_cornerExp_eq (u := -q) hT hz₂ (by rwa [norm_neg]) ?_).trans ?_
    · rw [hw, hwT]
      rw [hqae]
      field_simp
      ring
    · rw [norm_neg]
      linarith [norm_nonneg q]
  · rw [show doubleDeriv H z - d = -(q / (1 - q)) by
      rw [hD, hd]
      have h1 : e - 1 ≠ 0 := fun h => he1 (by linear_combination -h)
      rw [hqae]
      field_simp
      ring, norm_neg]
    exact hn₂
  · rw [show cornerDeriv 0 (doubleTurn H z - H * I) * doubleDeriv H z = (1 - q)⁻¹ by
      rw [cornerDeriv, hwT, hD]
      rw [hqae]
      rw [show 1 - (e - 1) / (e - a) = (1 - a) / (e - a) by field_simp; ring]
      field_simp
      ring]
    exact hn₁
  · rw [cornerDeriv, hw, hd]
    have h1 : e - 1 ≠ 0 := fun h => he1 (by linear_combination -h)
    rw [show 1 - (e - 1) / e = 1 / e by field_simp; ring]
    field_simp
  · rw [hd, cornerDeriv, ← he]
    have h1 : e - 1 ≠ 0 := fun h => he1 (by linear_combination -h)
    field_simp
    ring

/-- **The double turn above the middle of a long neck.** -/
theorem doubleTurn_near_upper (hH : 0 < H) (hz : z ∈ complexStrip)
    (he : ‖cornerExp 0 z‖ ≤ 1 / 2) :
    let w := cornerMap 0 (z - H * I)
    ‖doubleTurn H z - w‖ ≤ 2 * ‖cornerExp 0 z‖ ∧
      ‖doubleDeriv H z - cornerDeriv H z‖ ≤ 2 * ‖cornerExp 0 z‖ ∧
      cornerDeriv 0 (doubleTurn H z) * doubleDeriv H z = cornerDeriv 0 w * cornerDeriv H z ∧
      cornerDeriv 0 w * cornerDeriv H z = -(1 + cornerDeriv H z) := by
  intro w
  set e := cornerExp 0 z with hedef
  set a := (Real.exp (-(π * H)) : ℂ) with hadef
  have hzH := sub_mul_I_mem hz H
  have hz₂ : w ∈ complexStrip := mapsTo_cornerMap hzH
  have h0 : e ≠ 0 := Complex.exp_ne_zero _
  have ha0 : a ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have ha1 : (1 : ℂ) - a ≠ 0 := by
    rw [hadef, ← ofReal_one, ← ofReal_sub, ofReal_ne_zero]
    linarith [exp_neg_pi_mul_lt_one hH]
  obtain ⟨-, hn₂⟩ := norm_inv_one_sub_sub_one_le he
  have he1 : 1 - e ≠ 0 := fun h => cornerExp_sub_one_ne_zero (c := 0) hz
    (by rw [← hedef]; linear_combination -h)
  have hE : cornerExp H z = e / a := by
    rw [cornerExp_eq_mul H z, eq_div_iff ha0, hadef, mul_right_comm, ← ofReal_mul,
      ← Real.exp_add]
    simp [hedef]
  have hE1 : e / a - 1 ≠ 0 := hE ▸ cornerExp_sub_one_ne_zero hz
  have hea : e - a ≠ 0 := fun h => hE1 (by rw [sub_eq_zero.1 h, div_self ha0, sub_self])
  have hae : a - e ≠ 0 := fun h => hea (by linear_combination -h)
  have hwT : cornerExp 0 (doubleTurn H z) = a * (e - 1) / (e - a) := by
    rw [cornerExp_zero_doubleTurn hH hz]
  have hw : cornerExp 0 w = a / (a - e) := by
    rw [cornerExp_zero_cornerMap hzH, cornerExp_zero_sub_mul_I, hE]
    field_simp
  have hk : cornerDeriv H z = e / (a - e) := by
    rw [cornerDeriv, hE]
    field_simp
  have hD : doubleDeriv H z = e * (1 - a) / ((a - e) * (1 - e)) := by
    rw [doubleDeriv_eq hH hz, hE, ← hedef, ← hadef]
    field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (norm_sub_le_of_cornerExp_eq (u := -e) hz₂ (mapsTo_doubleTurn hz)
      (by rwa [norm_neg]) ?_).trans ?_
    · rw [hw, hwT]
      field_simp
      ring
    · rw [norm_neg]
      linarith [norm_nonneg e]
  · rw [show doubleDeriv H z - cornerDeriv H z = e / (1 - e) * (e / (a - e) - a / (a - e)) by
      rw [hD, hk]; field_simp; ring, ← sub_div, show (e - a) / (a - e) = -1 by
      rw [← neg_sub a e, neg_div, div_self hae], mul_neg_one, norm_neg]
    exact hn₂
  · rw [cornerDeriv, hwT, hD, cornerDeriv, hw, hk]
    rw [show 1 - a * (e - 1) / (e - a) = e * (1 - a) / (e - a) by field_simp; ring,
      show 1 - a / (a - e) = -e / (a - e) by field_simp; ring]
    field_simp
    ring
  · rw [cornerDeriv, hw, hk, show 1 - a / (a - e) = -e / (a - e) by field_simp; ring]
    field_simp
    ring

end FloerTheory.RectangleSigns

end
