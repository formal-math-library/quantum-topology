/-
Periodic profiles and a turning map of the plane for a crossing made by a finger of a band.
-/
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Skein.TorusChart
import Canon.Lemmas.Analysis.PlanePartials

/-!
# Profiles for a finger of a band

The plane carries the coordinates `(v, Y)`, and `Y` is read modulo `96`.  The *finger domain* is
the set of the `(X, v)` with `lower X ≤ v ≤ 24`: a winding band with a tongue at every multiple
of `96`, reaching down to `v = -12`.  The map `(X, v) ↦ (v, fingerY X v)` lays it out as a ring
`16 ≤ v ≤ 24` with a finger of half-width exactly `1/4` along the first axis.

The map `turn` of the plane fixes the finger where `v ≥ 3`, translates it by `(0, -96)` where
`v ≤ -3`, and lays the piece between these along the bands of the `0`-smoothing: from the positive
first axis down the second axis and round to the negative first axis one period below.

## Main definitions

* `FurtherTheory.SkeinFinger.periodise`, `offset`, `lower`, `scale`, `fingerY`: the finger.
* `FurtherTheory.SkeinFinger.turn`, `shift`: the turning map, and its periodic version.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace FurtherTheory.SkeinFinger

open Skein (smoothAbs contDiff_smoothAbs one_le_smoothAbs smoothAbs_pos abs_le_smoothAbs
  smoothAbs_eq_abs_of_le smoothAbs_le smoothAbs_neg)

/-! ### Periodic functions -/

/-- The function of period `96` which agrees with `g` on `[-48, 48)`. -/
def periodise (g : ℝ → ℝ) (X : ℝ) : ℝ :=
  g (96 * (X / 96 - round (X / 96)))

/-- A function vanishing outside `(-1, 1)` periodises smoothly. -/
theorem contDiff_periodise {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (h0 : ∀ e, 1 ≤ |e| → g e = 0) :
    ContDiff ℝ ∞ (periodise g) := by
  have key : ContDiff ℝ ∞ fun τ : ℝ => g (96 * (τ - round τ)) :=
    Real.contDiff_comp_sub_round (f := fun u => g (96 * u))
      (hg.comp (contDiff_const.mul contDiff_id)) (a := 1 / 4) (by norm_num) fun x h1 h2 => by
        show g (96 * (x - 1)) = g (96 * x)
        rw [h0 _ (by rw [abs_of_nonpos (by linarith)]; linarith),
          h0 _ (by rw [abs_of_nonneg (by linarith)]; linarith)]
  exact key.comp (contDiff_id.div_const 96)

/-- Near a multiple `96 m` the periodisation is the translate of the function. -/
theorem periodise_eq {g : ℝ → ℝ} (h0 : ∀ e, 1 ≤ |e| → g e = 0) (m : ℤ) {X : ℝ}
    (h : |X - 96 * m| ≤ 95) : periodise g X = g (X - 96 * m) := by
  have hr := abs_sub_round (X / 96)
  rw [abs_le] at h hr
  unfold periodise
  rcases eq_or_ne (round (X / 96)) m with hm | hm
  · rw [hm]
    congr 1
    ring
  have hd : (1 : ℝ) ≤ |(round (X / 96) : ℝ) - m| := by
    rw [← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hm)
  rw [le_abs] at hd
  rw [h0 _ (by rw [le_abs]; rcases hd with hd | hd
               · right; linarith
               · left; linarith),
    h0 _ (by rw [le_abs]; rcases hd with hd | hd
             · left; linarith
             · right; linarith)]

/-- Every number lies within `48` of a multiple of `96`. -/
theorem exists_int_abs_sub_le (X : ℝ) : ∃ m : ℤ, |X - 96 * m| ≤ 48 := by
  refine ⟨round (X / 96), ?_⟩
  have h := abs_le.1 (abs_sub_round (X / 96))
  rw [abs_le]
  constructor <;> linarith

/-- The periodisation has period `96`. -/
theorem periodise_add (g : ℝ → ℝ) (X : ℝ) (k : ℤ) :
    periodise g (X + 96 * k) = periodise g X := by
  unfold periodise
  have h : (X + 96 * k) / 96 = X / 96 + k := by ring
  rw [h, round_add_intCast]
  push_cast
  ring_nf

/-! ### The profiles -/

/-- A cut-off: `1` where `e² ≤ 81/100`, `0` where `e² ≥ 1`. -/
def cut (e : ℝ) : ℝ :=
  smoothTransition ((1 - e * e) * (100 / 19))

/-- The cut-off is `1` on `[-9/10, 9/10]`. -/
theorem cut_eq_one {e : ℝ} (h : |e| ≤ 9 / 10) : cut e = 1 := by
  refine smoothTransition.one_of_one_le ?_
  nlinarith [abs_le.1 h]

/-- The cut-off vanishes off `(-1, 1)`. -/
theorem cut_eq_zero {e : ℝ} (h : 1 ≤ |e|) : cut e = 0 := by
  refine smoothTransition.zero_of_nonpos ?_
  nlinarith [sq_abs e, abs_nonneg e]

/-- The cut-off is even. -/
theorem cut_neg (e : ℝ) : cut (-e) = cut e := by
  rw [cut, cut, neg_mul_neg]

/-- The cut-off is smooth. -/
theorem contDiff_cut : ContDiff ℝ ∞ cut :=
  smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.mul contDiff_id)).mul
    contDiff_const)

/-- The offset from the nearest multiple of `96`, cut off away from these multiples. -/
def offset : ℝ → ℝ :=
  periodise fun e => e * cut e

/-- The cut-off offset vanishes off `(-1, 1)`. -/
theorem offset_vanish (e : ℝ) (h : 1 ≤ |e|) : e * cut e = 0 := by
  rw [cut_eq_zero h, mul_zero]

/-- The offset is smooth. -/
theorem contDiff_offset : ContDiff ℝ ∞ offset :=
  contDiff_periodise (contDiff_id.mul contDiff_cut) offset_vanish

/-- Near a multiple of `96` the offset is the difference from it. -/
theorem offset_eq {m : ℤ} {X : ℝ} (h : |X - 96 * m| ≤ 9 / 10) : offset X = X - 96 * m := by
  rw [offset, periodise_eq offset_vanish m (by linarith), cut_eq_one h, mul_one]

/-- The offset is bounded by `1`. -/
theorem abs_offset_le (X : ℝ) : |offset X| ≤ 1 := by
  obtain ⟨m, hm⟩ := exists_int_abs_sub_le X
  rw [offset, periodise_eq offset_vanish m (by linarith)]
  rcases le_total 1 |X - 96 * (m : ℝ)| with h | h
  · rw [offset_vanish _ h, abs_zero]; norm_num
  · have hc : 0 ≤ cut (X - 96 * m) := smoothTransition.nonneg _
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_one₀ h (smoothTransition.nonneg _) (smoothTransition.le_one _)

/-- The offset has period `96`. -/
theorem offset_add (X : ℝ) (k : ℤ) : offset (X + 96 * k) = offset X :=
  periodise_add _ X k

/-- The offset is odd. -/
theorem offset_neg (X : ℝ) : offset (-X) = -offset X := by
  obtain ⟨m, hm⟩ := exists_int_abs_sub_le X
  have e : -X - 96 * ((-m : ℤ) : ℝ) = -(X - 96 * m) := by push_cast; ring
  rw [offset, periodise_eq offset_vanish m (X := X) (by linarith),
    periodise_eq offset_vanish (-m) (X := -X) (by rw [e, abs_neg]; linarith), e]
  simp only [cut_neg, neg_mul]

/-- The depression of the lower edge of the domain. -/
def dent (e : ℝ) : ℝ :=
  cut e * (8 * smoothAbs (5 * e) - 40)

/-- The depression vanishes off `(-1, 1)`. -/
theorem dent_vanish (e : ℝ) (h : 1 ≤ |e|) : dent e = 0 := by
  rw [dent, cut_eq_zero h, zero_mul]

/-- The lower edge of the finger domain. -/
def lower (X : ℝ) : ℝ :=
  20 + periodise dent X

/-- The lower edge is smooth. -/
theorem contDiff_lower : ContDiff ℝ ∞ lower :=
  contDiff_const.add (contDiff_periodise (contDiff_cut.mul ((contDiff_const.mul
    (contDiff_smoothAbs.comp (contDiff_const.mul contDiff_id))).sub contDiff_const)) dent_vanish)

/-- The lower edge has period `96`. -/
theorem lower_add (X : ℝ) (k : ℤ) : lower (X + 96 * k) = lower X := by
  rw [lower, lower, periodise_add]

/-- The lower edge is even. -/
theorem lower_neg (X : ℝ) : lower (-X) = lower X := by
  obtain ⟨m, hm⟩ := exists_int_abs_sub_le X
  have e : -X - 96 * ((-m : ℤ) : ℝ) = -(X - 96 * m) := by push_cast; ring
  rw [lower, lower, periodise_eq dent_vanish m (X := X) (by linarith),
    periodise_eq dent_vanish (-m) (X := -X) (by rw [e, abs_neg]; linarith), e]
  simp only [dent, cut_neg, mul_neg, smoothAbs_neg]

/-- The lower edge near a multiple of `96`. -/
theorem lower_eq {m : ℤ} {X : ℝ} (h : |X - 96 * m| ≤ 9 / 10) :
    lower X = -20 + 8 * smoothAbs (5 * (X - 96 * m)) := by
  rw [lower, periodise_eq dent_vanish m (by linarith), dent, cut_eq_one h]
  ring

/-- The lower edge lies below `20`. -/
theorem lower_le (X : ℝ) : lower X ≤ 20 := by
  obtain ⟨m, hm⟩ := exists_int_abs_sub_le X
  rw [lower, periodise_eq dent_vanish m (by linarith)]
  rcases le_total 1 |X - 96 * (m : ℝ)| with h | h
  · rw [dent_vanish _ h]; norm_num
  · have h5 : smoothAbs (5 * (X - 96 * m)) ≤ 5 := by
      rcases le_total (3 / 2) |5 * (X - 96 * (m : ℝ))| with h' | h'
      · rw [smoothAbs_eq_abs_of_le h', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
        linarith
      · linarith [smoothAbs_le (5 * (X - 96 * (m : ℝ)))]
    have hc : 0 ≤ cut (X - 96 * m) := smoothTransition.nonneg _
    have := mul_nonneg hc (by linarith : 0 ≤ 40 - 8 * smoothAbs (5 * (X - 96 * m)))
    rw [dent]
    linarith

/-- The tongues reach down to `-12` at most. -/
theorem neg_twelve_le_lower (X : ℝ) : -12 ≤ lower X := by
  obtain ⟨m, hm⟩ := exists_int_abs_sub_le X
  rw [lower, periodise_eq dent_vanish m (by linarith), dent]
  have h1 := one_le_smoothAbs (5 * (X - 96 * (m : ℝ)))
  have hc0 : 0 ≤ cut (X - 96 * m) := smoothTransition.nonneg _
  have hc1 : cut (X - 96 * m) ≤ 1 := smoothTransition.le_one _
  nlinarith

/-- Below height `16` the domain consists of the fingers. -/
theorem exists_near_of_lower_lt {X : ℝ} (h : lower X < 16) :
    ∃ m : ℤ, |X - 96 * m| < 9 / 10 := by
  obtain ⟨m, hm⟩ := exists_int_abs_sub_le X
  refine ⟨m, ?_⟩
  by_contra hn
  rw [not_lt] at hn
  rw [lower, periodise_eq dent_vanish m (by linarith)] at h
  rcases le_total 1 |X - 96 * (m : ℝ)| with h' | h'
  · rw [dent_vanish _ h'] at h
    linarith
  · have h5 : 9 / 2 ≤ smoothAbs (5 * (X - 96 * m)) := by
      refine le_trans ?_ (abs_le_smoothAbs _)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      linarith
    have hc1 : cut (X - 96 * m) ≤ 1 := smoothTransition.le_one _
    have hc0 : 0 ≤ cut (X - 96 * m) := smoothTransition.nonneg _
    rw [dent] at h
    nlinarith

/-- The factor by which the finger is compressed across. -/
def scale (v : ℝ) : ℝ :=
  (1 - smoothTransition ((v - 13) / 2)) * (10 / smoothAbs (v + 20)) +
    smoothTransition ((v - 13) / 2)

/-- The compression factor is smooth. -/
theorem contDiff_scale : ContDiff ℝ ∞ scale := by
  have h : ContDiff ℝ ∞ fun v : ℝ => smoothTransition ((v - 13) / 2) :=
    smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const 2)
  exact ((contDiff_const.sub h).mul (contDiff_const.div
    (contDiff_smoothAbs.comp (contDiff_id.add contDiff_const))
    fun v => (smoothAbs_pos _).ne')).add h

/-- The compression factor is positive. -/
theorem scale_pos (v : ℝ) : 0 < scale v := by
  have h0 : 0 ≤ smoothTransition ((v - 13) / 2) := smoothTransition.nonneg _
  have hs := div_pos (by norm_num : (0 : ℝ) < 10) (smoothAbs_pos (v + 20))
  rw [scale]
  rcases h0.eq_or_lt with h | h
  · rw [← h]; linarith
  · have := mul_nonneg (sub_nonneg.2 (smoothTransition.le_one ((v - 13) / 2))) hs.le
    linarith

/-- Above height `15` nothing is compressed. -/
theorem scale_eq_one {v : ℝ} (h : 15 ≤ v) : scale v = 1 := by
  rw [scale, smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The compression factor along the finger. -/
theorem scale_eq {v : ℝ} (h : -12 ≤ v) (h' : v ≤ 13) : scale v = 10 / (v + 20) := by
  rw [scale, smoothTransition.zero_of_nonpos (by linarith),
    smoothAbs_eq_abs_of_le (by rw [le_abs]; left; linarith), abs_of_nonneg (by linarith)]
  ring

/-- The compression factor is at most `1` above height `-10`. -/
theorem scale_le_one {v : ℝ} (h : -10 ≤ v) : scale v ≤ 1 := by
  have hs : 10 / smoothAbs (v + 20) ≤ 1 := by
    rw [div_le_one (smoothAbs_pos _), smoothAbs_eq_abs_of_le (by rw [le_abs]; left; linarith),
      abs_of_nonneg (by linarith)]
    linarith
  have h0 := smoothTransition.le_one ((v - 13) / 2)
  rw [scale]
  nlinarith

/-- The second coordinate of the point `(X, v)` of the finger domain. -/
def fingerY (X v : ℝ) : ℝ :=
  X - (1 - scale v) * offset X

/-- Above height `15` the layout keeps `X`. -/
theorem fingerY_of_le {X v : ℝ} (h : 15 ≤ v) : fingerY X v = X := by
  rw [fingerY, scale_eq_one h]
  ring

/-- The layout near a multiple of `96`. -/
theorem fingerY_eq {m : ℤ} {X v : ℝ} (h : |X - 96 * m| ≤ 9 / 10) :
    fingerY X v = 96 * m + scale v * (X - 96 * m) := by
  rw [fingerY, offset_eq h]
  ring

/-- The layout commutes with the period. -/
theorem fingerY_add (X v : ℝ) (k : ℤ) : fingerY (X + 96 * k) v = fingerY X v + 96 * k := by
  rw [fingerY, fingerY, offset_add]
  ring

/-- The layout is odd. -/
theorem fingerY_neg (X v : ℝ) : fingerY (-X) v = -fingerY X v := by
  rw [fingerY, fingerY, offset_neg]
  ring

/-- Below height `15` a point of the domain lies in a finger, which has half-width at most
`9/10` everywhere and at most `1/4` below height `13`. -/
theorem exists_window {X v : ℝ} (hl : lower X ≤ v) (hv : v < 15) :
    ∃ m : ℤ, |X - 96 * m| < 9 / 10 ∧ fingerY X v = 96 * m + scale v * (X - 96 * m) ∧
      |scale v * (X - 96 * m)| < 9 / 10 ∧ (v ≤ 13 → |scale v * (X - 96 * m)| ≤ 1 / 4) := by
  obtain ⟨m, hm⟩ := exists_near_of_lower_lt (lt_of_le_of_lt hl (by linarith))
  have h13 : v ≤ 13 → |scale v * (X - 96 * m)| ≤ 1 / 4 := by
    intro h
    have h12 := le_trans (neg_twelve_le_lower X) hl
    have hsA := abs_le_smoothAbs (5 * (X - 96 * (m : ℝ)))
    rw [lower_eq hm.le] at hl
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)] at hsA
    rw [abs_mul, abs_of_pos (scale_pos v), scale_eq h12 h, div_mul_eq_mul_div,
      div_le_iff₀ (by linarith)]
    linarith
  refine ⟨m, hm, fingerY_eq hm.le, ?_, h13⟩
  rcases le_or_gt v 13 with h | h
  · linarith [h13 h]
  · rw [abs_mul, abs_of_pos (scale_pos v)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (scale_le_one (by linarith))) hm

/-- Conversely the finger fills the strip of half-width `1/4` for `-4 ≤ v ≤ 4`. -/
theorem exists_fingerY_eq {m : ℤ} {v y : ℝ} (hv : |v| ≤ 4) (hy : |y| ≤ 1 / 4) :
    ∃ X, lower X ≤ v ∧ fingerY X v = 96 * m + y := by
  obtain ⟨hv1, hv2⟩ := abs_le.1 hv
  have hs := scale_pos v
  have e : (96 * m + y / scale v) - 96 * (m : ℝ) = y / scale v := by ring
  have hb : |y / scale v| ≤ (v + 20) / 40 := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, scale_eq (by linarith) (by linarith)]
    calc |y| ≤ 1 / 4 := hy
      _ = (v + 20) / 40 * (10 / (v + 20)) := by
        have hv20 : v + 20 ≠ 0 := by linarith
        field_simp
        ring
  have hb9 : |96 * (m : ℝ) + y / scale v - 96 * m| ≤ 9 / 10 := by rw [e]; linarith
  refine ⟨96 * m + y / scale v, ?_, ?_⟩
  · rw [lower_eq hb9, e]
    rcases le_total (3 / 2) |5 * (y / scale v)| with h' | h'
    · rw [smoothAbs_eq_abs_of_le h', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      linarith
    · have h2 : smoothAbs (5 * (y / scale v)) ≤ 2 := by
        have hq : |5 * (y / scale v)| ^ 2 ≤ (3 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h' 2
        rw [sq_abs] at hq
        rw [smoothAbs, sqrt_le_left (by norm_num)]
        nlinarith [smoothTransition.le_one (2 - 5 * (y / scale v) * (5 * (y / scale v)))]
      linarith
  · rw [fingerY_eq hb9, e, mul_div_cancel₀ _ hs.ne']

/-! ### The turning map -/

/-- A step from `1` to `0`. -/
def drop (x : ℝ) : ℝ :=
  smoothTransition ((3 - x) / 6)

/-- The coordinate along the turned finger. -/
def along (p : ℝ × ℝ) : ℝ :=
  p.1 + p.2 - 96 * drop p.1

/-- The profile of the two successive arcs of `0`-smoothings one period apart. -/
def fold (U : ℝ) : ℝ :=
  (1 - smoothTransition ((-40 - U) / 16)) * -smoothAbs U +
    smoothTransition ((-40 - U) / 16) * (smoothAbs (U + 96) - 96)

/-- The profile on the first arc. -/
theorem fold_of_le {U : ℝ} (h : -92 ≤ U) : fold U = -smoothAbs U := by
  rw [fold]
  rcases le_or_gt (-40) U with h' | h'
  · rw [smoothTransition.zero_of_nonpos (by linarith)]; ring
  · rw [smoothAbs_eq_abs_of_le (u := U + 96) (by rw [le_abs]; left; linarith),
      smoothAbs_eq_abs_of_le (u := U) (by rw [le_abs]; right; linarith),
      abs_of_nonneg (a := U + 96) (by linarith), abs_of_nonpos (a := U) (by linarith)]
    ring

/-- The profile on the second arc. -/
theorem fold_of_ge {U : ℝ} (h : U ≤ -4) : fold U = smoothAbs (U + 96) - 96 := by
  rw [fold]
  rcases le_or_gt U (-56) with h' | h'
  · rw [smoothTransition.one_of_one_le (by linarith)]; ring
  · rw [smoothAbs_eq_abs_of_le (u := U + 96) (by rw [le_abs]; left; linarith),
      smoothAbs_eq_abs_of_le (u := U) (by rw [le_abs]; right; linarith),
      abs_of_nonneg (a := U + 96) (by linarith), abs_of_nonpos (a := U) (by linarith)]
    ring

/-- The turning map. -/
def turn (p : ℝ × ℝ) : ℝ × ℝ :=
  ((along p - (fold (along p) + 2 * p.2)) / 2, (along p + (fold (along p) + 2 * p.2)) / 2)

/-- A left inverse of the turning map, up to the coordinate along the finger. -/
def unturn (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + q.2, (q.2 - q.1 - fold (q.1 + q.2)) / 2)

/-- The left inverse recovers the coordinate along the finger and the one across it. -/
theorem unturn_turn (p : ℝ × ℝ) : unturn (turn p) = (along p, p.2) := by
  simp only [unturn, turn]
  rw [show (along p - (fold (along p) + 2 * p.2)) / 2 + (along p + (fold (along p) + 2 * p.2)) / 2
    = along p by ring]
  exact Prod.ext rfl (by ring)

/-- The step is smooth. -/
theorem contDiff_drop : ContDiff ℝ ∞ drop :=
  smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 6)

/-- The profile is smooth. -/
theorem contDiff_fold : ContDiff ℝ ∞ fold := by
  have h : ContDiff ℝ ∞ fun U : ℝ => smoothTransition ((-40 - U) / 16) :=
    smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 16)
  exact ((contDiff_const.sub h).mul contDiff_smoothAbs.neg).add
    (h.mul ((contDiff_smoothAbs.comp (contDiff_id.add contDiff_const)).sub contDiff_const))

/-- The coordinate along the finger is smooth. -/
theorem contDiff_along : ContDiff ℝ ∞ along :=
  (contDiff_fst.add contDiff_snd).sub (contDiff_const.mul (contDiff_drop.comp contDiff_fst))

/-- The turning map is smooth. -/
theorem contDiff_turn : ContDiff ℝ ∞ turn := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => fold (along p) + 2 * p.2 :=
    (contDiff_fold.comp contDiff_along).add (contDiff_const.mul contDiff_snd)
  exact ((contDiff_along.sub h).div_const 2).prodMk ((contDiff_along.add h).div_const 2)

/-- The left inverse is smooth. -/
theorem contDiff_unturn : ContDiff ℝ ∞ unturn :=
  (contDiff_fst.add contDiff_snd).prodMk
    (((contDiff_snd.sub contDiff_fst).sub
      (contDiff_fold.comp (contDiff_fst.add contDiff_snd))).div_const 2)

/-- The negated step is monotone. -/
theorem monotone_neg_drop : Monotone fun x => -(96 * drop x) := fun a b h => by
  have : drop b ≤ drop a := smoothTransition.monotone (by linarith)
  show -(96 * drop a) ≤ -(96 * drop b)
  linarith

/-- The coordinate along the finger increases strictly. -/
theorem strictMono_along (y : ℝ) : StrictMono fun x => along (x, y) := fun a b h => by
  have : -(96 * drop a) ≤ -(96 * drop b) := monotone_neg_drop h.le
  show a + y - 96 * drop a < b + y - 96 * drop b
  linarith

/-- The turning map is injective. -/
theorem injective_turn : Function.Injective turn := fun p q h => by
  have h' := congrArg unturn h
  rw [unturn_turn, unturn_turn, Prod.mk.injEq] at h'
  refine Prod.ext ?_ h'.2
  refine (strictMono_along p.2).injective ?_
  calc along (p.1, p.2) = along q := h'.1
    _ = along (q.1, p.2) := by rw [h'.2]

/-- The turning map is immersed. -/
theorem injective_fderiv_turn (p : ℝ × ℝ) : Function.Injective (fderiv ℝ turn p) := by
  refine injective_fderiv_of_comp (contDiff_unturn.differentiable (by simp) _)
    (contDiff_turn.differentiable (by simp) _) ?_
  have e : unturn ∘ turn = fun p : ℝ × ℝ => (along p, p.2) := funext unturn_turn
  rw [e]
  obtain ⟨x, y⟩ := p
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => (along p, p.2)) (x, y) :=
    (contDiff_along.prodMk contDiff_snd).differentiable (by simp) _
  have hdd : DifferentiableAt ℝ drop x := contDiff_drop.differentiable (by simp) _
  have hA : HasDerivAt (fun t : ℝ => (along (t, y), y)) (1 - 96 * deriv drop x, (0 : ℝ)) x :=
    (((hasDerivAt_id x).add_const y).sub (hdd.hasDerivAt.const_mul 96)).prodMk
      (hasDerivAt_const x y)
  have hB : HasDerivAt (fun t : ℝ => (along (x, t), t)) ((1 : ℝ), (1 : ℝ)) y :=
    ((((hasDerivAt_id y).const_add x).sub_const (96 * drop x))).prodMk (hasDerivAt_id y)
  refine injective_fderiv_of_partials hd hA hB ?_
  have hanti : Antitone drop := fun a b h => smoothTransition.monotone (by linarith)
  have : deriv drop x ≤ 0 := hanti.deriv_nonpos
  simp only
  intro h
  linarith

/-- Where `x ≥ 3` the turning map fixes the finger. -/
theorem turn_of_ge {x y : ℝ} (hx : 3 ≤ x) (hy : |y| ≤ 1) : turn (x, y) = (x, y) := by
  have hy' := abs_le.1 hy
  have hd : drop x = 0 := smoothTransition.zero_of_nonpos (by linarith)
  have hf : fold (x + y) = -(x + y) := by
    rw [fold_of_le (by linarith), smoothAbs_eq_abs_of_le (by rw [le_abs]; left; linarith),
      abs_of_nonneg (by linarith)]
  simp only [turn, along, hd, mul_zero, sub_zero, hf]
  refine Prod.ext ?_ ?_ <;> (show _ = _; ring)

/-- Where `x ≤ -3` it lowers the finger by one period. -/
theorem turn_of_le {x y : ℝ} (hx : x ≤ -3) (hy : |y| ≤ 1) : turn (x, y) = (x, y - 96) := by
  have hy' := abs_le.1 hy
  have hd : drop x = 1 := smoothTransition.one_of_one_le (by linarith)
  have hf : fold (x + y - 96) = -(x + y) - 96 := by
    rw [fold_of_ge (by linarith), show x + y - 96 + 96 = x + y by ring,
      smoothAbs_eq_abs_of_le (by rw [le_abs]; right; linarith), abs_of_nonpos (by linarith)]
  simp only [turn, along, hd, mul_one, hf]
  refine Prod.ext ?_ ?_ <;> (show _ = _; ring)

/-- The periodic version of the turning map. -/
def shift (p : ℝ × ℝ) : ℝ × ℝ :=
  p + (turn (p.1, offset p.2) - (p.1, offset p.2))

/-- The periodic turning map is smooth. -/
theorem contDiff_shift : ContDiff ℝ ∞ shift := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, offset p.2) :=
    contDiff_fst.prodMk (contDiff_offset.comp contDiff_snd)
  exact contDiff_id.add ((contDiff_turn.comp h).sub h)

/-- The periodic turning map commutes with the period. -/
theorem shift_add (p : ℝ × ℝ) (k : ℤ) :
    shift (p + (0, 96 * (k : ℝ))) = shift p + (0, 96 * (k : ℝ)) := by
  simp only [shift, Prod.fst_add, Prod.snd_add, add_zero, offset_add]
  abel

/-- Near a multiple of `96` the periodic turning map is a translate of the turning map. -/
theorem shift_window {m : ℤ} {v y : ℝ} (h : |y - 96 * m| ≤ 9 / 10) :
    shift (v, y) = turn (v, y - 96 * m) + (0, 96 * (m : ℝ)) := by
  simp only [shift, offset_eq h]
  refine Prod.ext ?_ ?_ <;> simp
  ring

/-- Where `v ≥ 3` the periodic turning map is the identity. -/
theorem shift_of_ge {v y : ℝ} (h : 3 ≤ v) : shift (v, y) = (v, y) := by
  simp only [shift, turn_of_ge h (abs_offset_le y), sub_self, add_zero]

/-- Where `v ≤ -3` it lowers by one period. -/
theorem shift_of_le {v y : ℝ} (h : v ≤ -3) : shift (v, y) = (v, y - 96) := by
  simp only [shift, turn_of_le h (abs_offset_le y)]
  refine Prod.ext ?_ ?_ <;> simp
  ring

end FurtherTheory.SkeinFinger
