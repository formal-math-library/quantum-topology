/-
The crossings of the heights of the move of the basepoint over a period.
-/
import Canon.Lemmas.FloerAnalysis.ISO.TwoCrossings
import Canon.Lemmas.KnotFloer.SurgeryFormula.ProductProfiles

/-!
# Two crossings a period

A hump takes each value strictly between zero and one twice a period, at two points symmetric
about its centre.  So the first height of the move crosses the meridian twice, about the place
of its arc, and the second crosses the first twice, about the place of its own.

## Main results

* `KnotFloer.SurgeryFormula.exists_isTwoCrossing_dippedHeight`: the first height.
* `KnotFloer.SurgeryFormula.exists_isTwoCrossing_loweredHeight`: the difference.
-/

open Set Real Function
open scoped Real ContDiff
open FloerAnalysis.Isotopy (IsTwoCrossing)

noncomputable section

namespace KnotFloer.SurgeryFormula

variable {w p : ℝ}

/-- A hump is symmetric about its centre. -/
theorem cosineHump_reflect (w p u : ℝ) : cosineHump w p (2 * p - u) = cosineHump w p u := by
  rw [cosineHump, cosineHump, show 2 * p - u - p = -(u - p) by ring, Real.cos_neg]

/-- **A value of a hump over a period.** -/
theorem exists_cosineHump_crossings (hw : 0 < w) (hwπ : w ≤ π) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    ∃ x ∈ Ioo (p - w) p, cosineHump w p x = v ∧
      (∀ u ∈ Ioo x (2 * p - x), v < cosineHump w p u) ∧
        ∀ u ∈ Ioo (2 * p - x) (x + 2 * π), cosineHump w p u < v := by
  obtain ⟨x, hx, hxv, -, hsign⟩ := exists_cosineHump_eq (p := p) hw hwπ hv
  have hbelow : ∀ y, p - 2 * π + w ≤ y → y < x → cosineHump w p y < v := fun y h1 h2 =>
    sub_neg.1 (neg_of_mul_pos_right (hsign y h1 (h2.trans hx.2).le h2.ne) (by linarith))
  refine ⟨x, hx, hxv, fun u hu => ?_, fun u hu => ?_⟩
  · have habove : ∀ y, x < y → y ≤ p → v < cosineHump w p y := fun y h1 h2 =>
      sub_pos.1 (pos_of_mul_pos_right (hsign y (by linarith [hx.1]) h2 h1.ne') (by linarith))
    rcases le_or_gt u p with h | h
    · exact habove u hu.1 h
    · rw [← cosineHump_reflect]
      exact habove _ (by linarith [hu.2]) (by linarith)
  · rcases le_or_gt (p + w) u with h | h
    · rw [← (cosineHump_spec w p).2.1.sub_eq u]
      exact hbelow _ (by linarith) (by linarith [hu.2])
    · rw [← cosineHump_reflect]
      exact hbelow _ (by linarith) (by linarith [hu.1])

/-- **The first height crosses the meridian twice.** -/
theorem exists_isTwoCrossing_dippedHeight {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ x ∈ Ioo (8 / 5 : ℝ) 2, IsTwoCrossing (dippedHeight κ) x (4 - x) := by
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_four
  obtain ⟨x, hx, hxv, habove, hbelow⟩ := exists_cosineHump_crossings (w := 2 / 5) (p := 2)
    (by norm_num) (by linarith) (v := 2 / 3) ⟨by norm_num, by norm_num⟩
  rw [show (2 : ℝ) * 2 = 4 by norm_num] at habove hbelow
  have hx1 : 8 / 5 < x := by linarith [hx.1]
  have hdip : ∀ u ∈ Icc x (4 - x),
      dippedHeight κ u = -(1 / 8) + 3 / 16 * cosineHump (2 / 5) 2 u := fun u hu => by
    rw [dippedHeight, cosineHump_eq_zero (w := 1 / 4) (p := π) (by norm_num)
      (by rw [abs_of_neg (by linarith [hu.2])]; linarith [hu.2])
      (by rw [abs_of_neg (by linarith [hu.2])]; linarith [hu.1])]
    ring
  have hle : x ≤ 4 - x := by linarith [hx.2]
  have h0 : dippedHeight κ x = 0 := by
    rw [hdip x ⟨le_rfl, hle⟩, hxv]
    norm_num
  have h1 : dippedHeight κ (4 - x) = 0 := by
    rw [hdip _ ⟨hle, le_rfl⟩, show (4 : ℝ) - x = 2 * 2 - x by norm_num, cosineHump_reflect, hxv]
    norm_num
  exact ⟨x, ⟨hx1, hx.2⟩, {
    contDiff := (productHeight_spec κ 0).1.1
    periodic := (productHeight_spec κ 0).1.2
    lt := by linarith [hx.2]
    lt_add := by linarith
    eq_zero_left := h0
    eq_zero_right := h1
    deriv_left := dippedHeight_eq_zero hκ h0
    deriv_right := dippedHeight_eq_zero hκ h1
    pos := fun u hu => by
      rw [hdip u (Ioo_subset_Icc_self hu)]
      linarith [habove u hu]
    neg := fun u hu => by
      have hb := ((cosineHump_spec (1 / 4) π).2.2 u).1
      rw [dippedHeight]
      nlinarith [hbelow u hu] }⟩

/-- **The second height crosses the first twice.** -/
theorem exists_isTwoCrossing_loweredHeight (κ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x ∈ Ioo (1 / 2 : ℝ) (3 / 4),
      IsTwoCrossing (fun u => loweredHeight κ δ u - dippedHeight κ u) x (3 / 2 - x) := by
  have hπ := Real.pi_gt_three
  obtain ⟨x, hx, hxv, habove, hbelow⟩ := exists_cosineHump_crossings (w := 1 / 4) (p := 3 / 4)
    (by norm_num) (by linarith) (v := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [show (2 : ℝ) * (3 / 4) = 3 / 2 by norm_num] at habove hbelow
  have hx1 : 1 / 2 < x := by linarith [hx.1]
  have hval : ∀ u, loweredHeight κ δ u - dippedHeight κ u =
      2 * δ * (cosineHump (1 / 4) (3 / 4) u - 1 / 2) - 3 / 16 * cosineHump (2 / 5) 2 u :=
    fun u => by
    rw [loweredHeight, dippedHeight]
    ring
  have harc : ∀ u ∈ Icc x (3 / 2 - x), cosineHump (2 / 5) 2 u = 0 := fun u hu =>
    cosineHump_eq_zero (by norm_num)
      (by rw [abs_of_neg (by linarith [hu.2])]; linarith [hu.2])
      (by rw [abs_of_neg (by linarith [hu.2])]; linarith [hu.1])
  have hle : x ≤ 3 / 2 - x := by linarith [hx.2]
  have h0 : loweredHeight κ δ x - dippedHeight κ x = 0 := by
    rw [hval, hxv, harc x ⟨le_rfl, hle⟩]
    ring
  have h1 : loweredHeight κ δ (3 / 2 - x) - dippedHeight κ (3 / 2 - x) = 0 := by
    rw [hval, harc _ ⟨hle, le_rfl⟩, show (3 / 2 : ℝ) - x = 2 * (3 / 4) - x by norm_num,
      cosineHump_reflect, hxv]
    ring
  exact ⟨x, ⟨hx1, hx.2⟩, {
    contDiff := (productHeight_spec κ δ).2.1.sub (productHeight_spec κ δ).1.1
    periodic := (productHeight_spec κ δ).2.2.sub (productHeight_spec κ δ).1.2
    lt := by linarith [hx.2]
    lt_add := by linarith
    eq_zero_left := h0
    eq_zero_right := h1
    deriv_left := loweredHeight_eq_dippedHeight hδ (sub_eq_zero.1 h0)
    deriv_right := loweredHeight_eq_dippedHeight hδ (sub_eq_zero.1 h1)
    pos := fun u hu => by
      rw [hval, harc u (Ioo_subset_Icc_self hu)]
      nlinarith [habove u hu]
    neg := fun u hu => by
      have ha := ((cosineHump_spec (2 / 5) 2).2.2 u).1
      rw [hval]
      nlinarith [hbelow u hu] }⟩

/-- Two crossings move with the angle. -/
theorem isTwoCrossing_comp_sub {φ : ℝ → ℝ} {a b : ℝ} (h : IsTwoCrossing φ a b) (c : ℝ) :
    IsTwoCrossing (fun u => φ (u - c)) (a + c) (b + c) :=
  { contDiff := h.contDiff.comp (contDiff_id.sub contDiff_const)
    periodic := fun u => by
      simp only [← h.periodic (u - c), sub_add_eq_add_sub]
    lt := by linarith [h.lt]
    lt_add := by linarith [h.lt_add]
    eq_zero_left := by simpa using h.eq_zero_left
    eq_zero_right := by simpa using h.eq_zero_right
    deriv_left := by simpa [deriv_comp_sub_const] using h.deriv_left
    deriv_right := by simpa [deriv_comp_sub_const] using h.deriv_right
    pos := fun u hu => h.pos _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    neg := fun u hu => h.neg _ ⟨by linarith [hu.1], by linarith [hu.2]⟩ }

end KnotFloer.SurgeryFormula

end
