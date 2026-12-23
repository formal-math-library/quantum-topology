/-
The level sets of the height along the hump.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Canon.Lemmas.Kontsevich.HumpCurve

/-!
# The levels of the hump

The height `sin s + 1/2 - sin² s` along the hump takes a value `τ` where `sin s` is one of the
two numbers `(1 ± √(3 - 4τ)) / 2`.  Between the local minimum `1/2` and the maxima `3/4` this
gives four points in a period, all in its upper half; their parameters are explicit
(`Kontsevich.humpPoint`) and move monotonically with `τ`.  Below `1/2` there are two points, in
the lower half of the period, one on each side of the lowest point.

## Main results

* `Kontsevich.humpHeight_eq_iff`: the level `τ` in terms of `sin s`.
* `Kontsevich.exists_eq_humpPoint`, `Kontsevich.humpHeight_humpPoint`,
  `Kontsevich.strictMono_humpPoint`: the four points of a level between `1/2` and `3/4`.
* `Kontsevich.humpPoint_zero_lt_of_lt` and its three companions: the two outer points move
  inwards and the two inner points move outwards when the height increases.
* `Kontsevich.not_alternate_of_humpHeight_lt_half`: a chord below the height `1/2` crosses no
  chord at another height.
* `Kontsevich.humpHeight_regular_iff`: the regular levels are those in `(-3/2, 3/4)` other
  than `1/2`.
-/

open Set Real

noncomputable section

namespace Kontsevich

/-! ### The values of `sin s` on a level -/

/-- `√(3 - 4τ)`: the difference of the two values of `sin s` on the level `τ` of the hump. -/
def humpDisc (τ : ℝ) : ℝ := √(3 - 4 * τ)

/-- The smaller of the two values of `sin s` at the points of the hump of height `τ`. -/
def humpSinLow (τ : ℝ) : ℝ := (1 - humpDisc τ) / 2

/-- The larger of the two values of `sin s` at the points of the hump of height `τ`. -/
def humpSinHigh (τ : ℝ) : ℝ := (1 + humpDisc τ) / 2

/-- The number `√(3 - 4τ)` is not negative. -/
theorem humpDisc_nonneg (τ : ℝ) : 0 ≤ humpDisc τ := Real.sqrt_nonneg _

/-- The square of `√(3 - 4τ)`, for `τ` up to the maximal height. -/
theorem humpDisc_sq {τ : ℝ} (h : τ ≤ 3 / 4) : humpDisc τ ^ 2 = 3 - 4 * τ :=
  Real.sq_sqrt (by linarith)

/-- Below the maximal height `√(3 - 4τ)` is positive. -/
theorem humpDisc_pos {τ : ℝ} (h : τ < 3 / 4) : 0 < humpDisc τ :=
  Real.sqrt_pos.2 (by linarith)

/-- Above the height `1/2` the number `√(3 - 4τ)` is less than one. -/
theorem humpDisc_lt_one {τ : ℝ} (h : 1 / 2 < τ) : humpDisc τ < 1 := by
  rw [humpDisc, Real.sqrt_lt' one_pos]
  linarith

/-- The number `√(3 - 4τ)` decreases strictly as the height increases. -/
theorem humpDisc_lt_humpDisc {τ₁ τ₀ : ℝ} (h : τ₁ < τ₀) (h0 : τ₀ ≤ 3 / 4) :
    humpDisc τ₀ < humpDisc τ₁ :=
  Real.sqrt_lt_sqrt (by linarith) (by linarith)

/-- At the height `1/2` of the local minimum `√(3 - 4τ)` is one. -/
theorem humpDisc_half : humpDisc (1 / 2) = 1 := by
  rw [humpDisc]
  norm_num

/-- At the maximal height `3/4` the number `√(3 - 4τ)` vanishes. -/
theorem humpDisc_three_quarters : humpDisc (3 / 4) = 0 := by
  rw [humpDisc]
  norm_num

/-- A point of the hump has height `τ` exactly when its `sin s` is one of the two values
`(1 ± √(3 - 4τ)) / 2`. -/
theorem humpHeight_eq_iff {τ : ℝ} (h : τ ≤ 3 / 4) (s : ℝ) :
    humpHeight s = τ ↔ Real.sin s = humpSinLow τ ∨ Real.sin s = humpSinHigh τ := by
  have hsq := humpDisc_sq h
  have key : humpHeight s - τ =
      -((Real.sin s - humpSinLow τ) * (Real.sin s - humpSinHigh τ)) := by
    rw [humpHeight_eq_sin, humpSinLow, humpSinHigh]
    linear_combination (-1 / 4 : ℝ) * hsq
  rw [← sub_eq_zero, key, neg_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-! ### The four points of a level between the local minimum and the maxima -/

/-- The parameters of the four points of the hump at a height `τ` between `1/2` and `3/4`, in
increasing order. -/
def humpPoint (i : Fin 4) (τ : ℝ) : ℝ :=
  ![Real.arcsin (humpSinLow τ), Real.arcsin (humpSinHigh τ),
    π - Real.arcsin (humpSinHigh τ), π - Real.arcsin (humpSinLow τ)] i

/-- The first point: the outer point on the right. -/
theorem humpPoint_zero (τ : ℝ) : humpPoint 0 τ = Real.arcsin (humpSinLow τ) := rfl

/-- The second point: the inner point on the right. -/
theorem humpPoint_one (τ : ℝ) : humpPoint 1 τ = Real.arcsin (humpSinHigh τ) := rfl

/-- The third point: the inner point on the left. -/
theorem humpPoint_two (τ : ℝ) : humpPoint 2 τ = π - Real.arcsin (humpSinHigh τ) := rfl

/-- The fourth point: the outer point on the left. -/
theorem humpPoint_three (τ : ℝ) : humpPoint 3 τ = π - Real.arcsin (humpSinLow τ) := rfl

section Band

variable {τ : ℝ}

/-- Above the height `1/2` the smaller value of `sin s` is positive. -/
theorem humpSinLow_pos (h1 : 1 / 2 < τ) : 0 < humpSinLow τ := by
  have := humpDisc_lt_one h1
  rw [humpSinLow]
  linarith

/-- Below the maximal height the smaller value of `sin s` is less than `1/2`. -/
theorem humpSinLow_lt_half (h2 : τ < 3 / 4) : humpSinLow τ < 1 / 2 := by
  have := humpDisc_pos h2
  rw [humpSinLow]
  linarith

/-- Below the maximal height the larger value of `sin s` is greater than `1/2`. -/
theorem half_lt_humpSinHigh (h2 : τ < 3 / 4) : 1 / 2 < humpSinHigh τ := by
  have := humpDisc_pos h2
  rw [humpSinHigh]
  linarith

/-- Above the height `1/2` the larger value of `sin s` is less than one. -/
theorem humpSinHigh_lt_one (h1 : 1 / 2 < τ) : humpSinHigh τ < 1 := by
  have := humpDisc_lt_one h1
  rw [humpSinHigh]
  linarith

/-- The values of `sin` at the four points. -/
theorem sin_humpPoint (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) (i : Fin 4) :
    Real.sin (humpPoint i τ) =
      ![humpSinLow τ, humpSinHigh τ, humpSinHigh τ, humpSinLow τ] i := by
  have hl := humpSinLow_pos h1
  have hl' := humpSinLow_lt_half h2
  have hh := half_lt_humpSinHigh h2
  have hh' := humpSinHigh_lt_one h1
  have e1 : Real.sin (Real.arcsin (humpSinLow τ)) = humpSinLow τ :=
    Real.sin_arcsin (by linarith) (by linarith)
  have e2 : Real.sin (Real.arcsin (humpSinHigh τ)) = humpSinHigh τ :=
    Real.sin_arcsin (by linarith) (by linarith)
  fin_cases i <;> simp [humpPoint, e1, e2]

/-- The values of `cos` at the four points. -/
theorem cos_humpPoint (τ : ℝ) (i : Fin 4) :
    Real.cos (humpPoint i τ) =
      ![√(1 - humpSinLow τ ^ 2), √(1 - humpSinHigh τ ^ 2),
        -√(1 - humpSinHigh τ ^ 2), -√(1 - humpSinLow τ ^ 2)] i := by
  fin_cases i <;> simp [humpPoint, Real.cos_arcsin]

/-- The four points lie at the height `τ`. -/
theorem humpHeight_humpPoint (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) (i : Fin 4) :
    humpHeight (humpPoint i τ) = τ := by
  rw [humpHeight_eq_iff h2.le, sin_humpPoint h1 h2]
  fin_cases i <;> simp

/-- The first point has a positive parameter. -/
theorem humpPoint_zero_pos (h1 : 1 / 2 < τ) : 0 < humpPoint 0 τ := by
  rw [humpPoint_zero, Real.arcsin_pos]
  exact humpSinLow_pos h1

/-- Below the maximal height the two values of `sin s` on a level are different. -/
theorem humpSinLow_lt_humpSinHigh (h2 : τ < 3 / 4) : humpSinLow τ < humpSinHigh τ := by
  have hd := humpDisc_pos h2
  rw [humpSinLow, humpSinHigh]
  linarith

/-- The first point comes before the second. -/
theorem humpPoint_zero_lt_one (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) :
    humpPoint 0 τ < humpPoint 1 τ := by
  have hl := humpSinLow_pos h1
  have hh' := humpSinHigh_lt_one h1
  rw [humpPoint_zero, humpPoint_one]
  exact Real.arcsin_lt_arcsin (by linarith) (humpSinLow_lt_humpSinHigh h2) hh'.le

/-- The second point comes before the local minimum at `π/2`. -/
theorem humpPoint_one_lt_pi_div_two (h1 : 1 / 2 < τ) : humpPoint 1 τ < π / 2 := by
  rw [humpPoint_one]
  exact Real.arcsin_lt_pi_div_two.2 (humpSinHigh_lt_one h1)

/-- The third point comes after the local minimum at `π/2`. -/
theorem pi_div_two_lt_humpPoint_two (h1 : 1 / 2 < τ) : π / 2 < humpPoint 2 τ := by
  have := humpPoint_one_lt_pi_div_two h1
  rw [humpPoint_one] at this
  rw [humpPoint_two]
  linarith

/-- The third point comes before the fourth. -/
theorem humpPoint_two_lt_three (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) :
    humpPoint 2 τ < humpPoint 3 τ := by
  have := humpPoint_zero_lt_one h1 h2
  rw [humpPoint_zero, humpPoint_one] at this
  rw [humpPoint_two, humpPoint_three]
  linarith

/-- The fourth point comes before `π`. -/
theorem humpPoint_three_lt_pi (h1 : 1 / 2 < τ) : humpPoint 3 τ < π := by
  have := humpPoint_zero_pos h1
  rw [humpPoint_zero] at this
  rw [humpPoint_three]
  linarith

/-- The four points are listed in increasing order. -/
theorem strictMono_humpPoint (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) :
    StrictMono fun i => humpPoint i τ := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have e1 := humpPoint_zero_lt_one h1 h2
  have e2 := (humpPoint_one_lt_pi_div_two h1).trans (pi_div_two_lt_humpPoint_two h1)
  have e3 := humpPoint_two_lt_three h1 h2
  fin_cases i
  · exact e1
  · exact e2
  · exact e3

/-- The four points lie in the upper half of the period. -/
theorem humpPoint_mem_Ioo (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) (i : Fin 4) :
    humpPoint i τ ∈ Ioo 0 π := by
  have hm := strictMono_humpPoint h1 h2
  have e0 := humpPoint_zero_pos h1
  have e3 := humpPoint_three_lt_pi h1
  constructor
  · exact lt_of_lt_of_le e0 (hm.monotone (Fin.zero_le i))
  · exact lt_of_le_of_lt (hm.monotone (Fin.le_last i)) e3

/-- Every point of the hump at a height `τ` between `1/2` and `3/4` is one of the four points. -/
theorem exists_eq_humpPoint (h1 : 1 / 2 < τ) (h2 : τ < 3 / 4) {s : ℝ}
    (hs : s ∈ Ico 0 (2 * π)) (h : humpHeight s = τ) : ∃ i, s = humpPoint i τ := by
  have hl := humpSinLow_pos h1
  have hh := half_lt_humpSinHigh h2
  rw [humpHeight_eq_iff h2.le] at h
  have hpos : 0 < Real.sin s := by
    rcases h with h | h <;> rw [h] <;> linarith
  have hlt : s < π := by
    by_contra hge
    rw [not_lt] at hge
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := s - 2 * π) (by linarith [hs.2])
      (by linarith)
    rw [Real.sin_sub_two_pi] at this
    linarith
  rcases le_or_gt s (π / 2) with hle | hgt
  · have e : Real.arcsin (Real.sin s) = s := Real.arcsin_sin (by linarith [hs.1]) hle
    rcases h with h | h
    · exact ⟨0, by simp [humpPoint, ← h, e]⟩
    · exact ⟨1, by simp [humpPoint, ← h, e]⟩
  · have e : Real.arcsin (Real.sin s) = π - s := by
      rw [← Real.sin_pi_sub]
      exact Real.arcsin_sin (by linarith) (by linarith)
    rcases h with h | h
    · exact ⟨3, by simp [humpPoint, ← h, e]⟩
    · exact ⟨2, by simp [humpPoint, ← h, e]⟩

end Band

/-! ### The four points move monotonically with the height -/

section Monotone

variable {τ₀ τ₁ : ℝ}

/-- The first point moves forwards when the height increases. -/
theorem humpPoint_zero_lt_of_lt (h1 : 1 / 2 < τ₁) (h : τ₁ < τ₀) (h2 : τ₀ < 3 / 4) :
    humpPoint 0 τ₁ < humpPoint 0 τ₀ := by
  have hd := humpDisc_lt_humpDisc h h2.le
  have hl := humpSinLow_pos h1
  have hl' := humpSinLow_lt_half h2
  rw [humpPoint_zero, humpPoint_zero]
  refine Real.arcsin_lt_arcsin (by linarith) ?_ (by linarith)
  rw [humpSinLow, humpSinLow]
  linarith

/-- The second point moves backwards when the height increases. -/
theorem humpPoint_one_lt_of_lt (h1 : 1 / 2 < τ₁) (h : τ₁ < τ₀) (h2 : τ₀ < 3 / 4) :
    humpPoint 1 τ₀ < humpPoint 1 τ₁ := by
  have hd := humpDisc_lt_humpDisc h h2.le
  have hh := half_lt_humpSinHigh h2
  have hh' := humpSinHigh_lt_one h1
  rw [humpPoint_one, humpPoint_one]
  refine Real.arcsin_lt_arcsin (by linarith) ?_ (by linarith)
  rw [humpSinHigh, humpSinHigh]
  linarith

/-- The third point moves forwards when the height increases. -/
theorem humpPoint_two_lt_of_lt (h1 : 1 / 2 < τ₁) (h : τ₁ < τ₀) (h2 : τ₀ < 3 / 4) :
    humpPoint 2 τ₁ < humpPoint 2 τ₀ := by
  have := humpPoint_one_lt_of_lt h1 h h2
  rw [humpPoint_one, humpPoint_one] at this
  rw [humpPoint_two, humpPoint_two]
  linarith

/-- The fourth point moves backwards when the height increases. -/
theorem humpPoint_three_lt_of_lt (h1 : 1 / 2 < τ₁) (h : τ₁ < τ₀) (h2 : τ₀ < 3 / 4) :
    humpPoint 3 τ₀ < humpPoint 3 τ₁ := by
  have := humpPoint_zero_lt_of_lt h1 h h2
  rw [humpPoint_zero, humpPoint_zero] at this
  rw [humpPoint_three, humpPoint_three]
  linarith

end Monotone

/-! ### Levels below the local minimum -/

/-- Where `sin s` is negative the hump lies below the height `1/2`. -/
theorem humpHeight_lt_half {s : ℝ} (h : Real.sin s < 0) : humpHeight s < 1 / 2 := by
  rw [humpHeight_eq_sin]
  nlinarith

/-- A point of the hump below the height `1/2` lies in the lower half of the period. -/
theorem pi_lt_of_humpHeight_lt_half {s : ℝ} (hs : s ∈ Ico 0 (2 * π))
    (h : humpHeight s < 1 / 2) : π < s := by
  by_contra hle
  rw [not_lt] at hle
  have := half_le_humpHeight (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hle)
  linarith

/-- A point of the hump at the height `1/2` or above lies in the upper half of the period. -/
theorem le_pi_of_half_le_humpHeight {s : ℝ} (hs : s ∈ Ico 0 (2 * π))
    (h : 1 / 2 ≤ humpHeight s) : s ≤ π := by
  by_contra hgt
  rw [not_le] at hgt
  have h1 := Real.sin_neg_of_neg_of_neg_pi_lt (x := s - 2 * π) (by linarith [hs.2]) (by linarith)
  rw [Real.sin_sub_two_pi] at h1
  have := humpHeight_lt_half h1
  linarith

/-- The height decreases strictly along the hump from `π` to the lowest point `3π/2`. -/
theorem strictAntiOn_humpHeight : StrictAntiOn humpHeight (Icc π (3 * π / 2)) := by
  intro s hs t ht hst
  have hpi := Real.pi_pos
  have h1 : Real.sin (s - π) < Real.sin (t - π) :=
    Real.strictMonoOn_sin ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith)
  have h2 : 0 ≤ Real.sin (s - π) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.1]) (by linarith [hs.2])
  rw [Real.sin_sub_pi] at h1 h2
  rw [Real.sin_sub_pi] at h1
  rw [humpHeight_eq_sin, humpHeight_eq_sin]
  nlinarith

/-- The height increases strictly along the hump from the lowest point `3π/2` to `2π`. -/
theorem strictMonoOn_humpHeight : StrictMonoOn humpHeight (Icc (3 * π / 2) (2 * π)) := by
  intro s hs t ht hst
  have hpi := Real.pi_pos
  have h1 : Real.sin (s - 2 * π) < Real.sin (t - 2 * π) :=
    Real.strictMonoOn_sin ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith)
  have h2 : Real.sin (t - 2 * π) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1])
  rw [Real.sin_sub_two_pi] at h1 h2
  rw [Real.sin_sub_two_pi] at h1
  rw [humpHeight_eq_sin, humpHeight_eq_sin]
  nlinarith

/-- Two points of the hump at one height below `1/2` lie on either side of the lowest point. -/
theorem le_three_pi_div_two_le_of_humpHeight_lt_half {b b' : ℝ} (hb : b ∈ Ico 0 (2 * π))
    (hb' : b' ∈ Ico 0 (2 * π)) (hbb : humpHeight b' = humpHeight b)
    (hhalf : humpHeight b < 1 / 2) (h : b < b') : b ≤ 3 * π / 2 ∧ 3 * π / 2 ≤ b' := by
  have hbπ : π < b := pi_lt_of_humpHeight_lt_half hb hhalf
  have hb'π : π < b' := pi_lt_of_humpHeight_lt_half hb' (hbb ▸ hhalf)
  constructor
  · by_contra hgt
    rw [not_le] at hgt
    have := strictMonoOn_humpHeight ⟨hgt.le, hb.2.le⟩ ⟨(hgt.trans h).le, hb'.2.le⟩ h
    linarith
  · by_contra hlt
    rw [not_le] at hlt
    have := strictAntiOn_humpHeight ⟨hbπ.le, (h.trans hlt).le⟩ ⟨hb'π.le, hlt.le⟩ h
    linarith

/-- Two chords of the hump at different heights, the lower one below the height `1/2` of the
local minimum, do not cross: their feet do not alternate along the period. -/
theorem not_alternate_of_humpHeight_lt_half {a a' b b' : ℝ} (ha : a ∈ Ico 0 (2 * π))
    (ha' : a' ∈ Ico 0 (2 * π)) (hb : b ∈ Ico 0 (2 * π)) (hb' : b' ∈ Ico 0 (2 * π))
    (haa : humpHeight a' = humpHeight a) (hbb : humpHeight b' = humpHeight b)
    (hlt : humpHeight b < humpHeight a) (hhalf : humpHeight b < 1 / 2)
    (h1 : a < a') (h2 : b < b') :
    ¬ ((a < b ∧ b < a' ∧ a' < b') ∨ (b < a ∧ a < b' ∧ b' < a')) := by
  have hbπ : π < b := pi_lt_of_humpHeight_lt_half hb hhalf
  have hb'π : π < b' := pi_lt_of_humpHeight_lt_half hb' (hbb ▸ hhalf)
  obtain ⟨hb3, hb'3⟩ := le_three_pi_div_two_le_of_humpHeight_lt_half hb hb' hbb hhalf h2
  rcases le_or_gt (1 / 2) (humpHeight a) with hge | hlt2
  · have e1 := le_pi_of_half_le_humpHeight ha hge
    have e2 := le_pi_of_half_le_humpHeight ha' (haa ▸ hge)
    rintro (⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩) <;> linarith
  · have haπ : π < a := pi_lt_of_humpHeight_lt_half ha hlt2
    have ha'π : π < a' := pi_lt_of_humpHeight_lt_half ha' (haa ▸ hlt2)
    obtain ⟨ha3, ha'3⟩ := le_three_pi_div_two_le_of_humpHeight_lt_half ha ha' haa hlt2 h1
    have hab : a < b := by
      by_contra hle
      rw [not_lt] at hle
      have := strictAntiOn_humpHeight.antitoneOn ⟨hbπ.le, hb3⟩ ⟨haπ.le, ha3⟩ hle
      linarith
    have hb'a' : b' < a' := by
      by_contra hle
      rw [not_lt] at hle
      have := strictMonoOn_humpHeight.monotoneOn ⟨ha'3, ha'.2.le⟩ ⟨hb'3, hb'.2.le⟩ hle
      linarith
    rintro (⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩) <;> linarith

/-! ### Critical values -/

/-- A point of the hump whose height is none of the critical values `1/2`, `3/4`, `-3/2` is not
a critical point of the height. -/
theorem deriv_humpHeight_ne_zero_of_ne {s : ℝ} (h1 : humpHeight s ≠ 1 / 2)
    (h2 : humpHeight s ≠ 3 / 4) (h3 : humpHeight s ≠ -3 / 2) : deriv humpHeight s ≠ 0 := by
  intro h
  rw [deriv_humpHeight_eq_zero_iff] at h
  rcases h with h | h
  · have hsq : (Real.sin s - 1) * (Real.sin s + 1) = 0 := by
      nlinarith [Real.sin_sq_add_cos_sq s]
    rcases mul_eq_zero.1 hsq with h' | h'
    · exact h1 (by rw [humpHeight_eq_sin, sub_eq_zero.1 h']; norm_num)
    · exact h3 (by rw [humpHeight_eq_sin, eq_neg_of_add_eq_zero_left h']; norm_num)
  · exact h2 ((humpHeight_eq_three_quarters_iff s).2 h)

/-- The regular levels of the hump: some point of the hump lies below the height `τ` and some
point above it, and no point at the height `τ` is critical, exactly when `τ` lies strictly
between `-3/2` and `3/4` and is not `1/2`. -/
theorem humpHeight_regular_iff (τ : ℝ) :
    ((∃ s t : ℝ, humpHeight s < τ ∧ τ < humpHeight t) ∧
        ∀ s : ℝ, humpHeight s = τ → deriv humpHeight s ≠ 0) ↔
      -3 / 2 < τ ∧ τ < 3 / 4 ∧ τ ≠ 1 / 2 := by
  constructor
  · rintro ⟨⟨s, t, hs, ht⟩, hreg⟩
    refine ⟨lt_of_le_of_lt (le_humpHeight s) hs, lt_of_lt_of_le ht (humpHeight_le t), ?_⟩
    intro h
    refine hreg (π / 2) (by rw [humpHeight_pi_div_two, h]) ?_
    rw [deriv_humpHeight_eq_zero_iff]
    exact Or.inl Real.cos_pi_div_two
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨3 * π / 2, π / 6, ?_, ?_⟩, ?_⟩
    · rw [humpHeight_three_pi_div_two]
      exact h1
    · rw [humpHeight_pi_div_six]
      exact h2
    · intro s hs
      exact deriv_humpHeight_ne_zero_of_ne (hs ▸ h3) (hs ▸ h2.ne) (hs ▸ h1.ne')

end Kontsevich
