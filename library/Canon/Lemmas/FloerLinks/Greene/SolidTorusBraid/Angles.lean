/-
The meridian angles of the segment of a one bridge braid at its crossings.
-/
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Surface
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Words

/-!
# The angles of the segment at the crossings

The segment has the slope `braidSlope w a n = a / n - 1 / (2 n (w + 1))`.  A monotone map of the
circle carries `0` and the end of the segment to the two feet of the tunnel, the points between
them near the rim and the other points near the centred hole; its values at the crossings are the
meridian angles of the knot there.

## Main results

* `crossingAngle_spec`: the angle is near the rim or near the centred hole as the letters say.
* `strictMono_turnAngle`: so the angles of the strands keep their order.
-/

open Set
open scoped Topology

noncomputable section

namespace FloerLinks.Greene.SolidTorusBraid

/-- The meridian angle of the feet of the tunnel. -/
def seamAngle : ℝ := Real.arccos seamCos

/-- The cosine of the seam angle. -/
theorem cos_seamAngle : Real.cos seamAngle = seamCos :=
  Real.cos_arccos (by linarith [seamCos_bounds.1]) (by linarith [seamCos_bounds.2])

/-- Numerical bounds on the seam angle. -/
theorem seamAngle_bounds : 1 / 2 < seamAngle ∧ seamAngle < Real.pi - 1 / 2 := by
  obtain ⟨h1, h2⟩ := seamCos_bounds
  have hc : 7 / 8 ≤ Real.cos (1 / 2) := by
    have := Real.one_sub_sq_div_two_le_cos (x := (1 / 2 : ℝ))
    linarith
  have h0 := Real.arccos_nonneg seamCos
  have hle := Real.arccos_le_pi seamCos
  constructor
  · by_contra h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (x := seamAngle) (y := 1 / 2) h0
      (by linarith [Real.pi_gt_three]) (not_lt.1 h)
    rw [cos_seamAngle] at this
    linarith
  · by_contra h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi - 1 / 2) (y := seamAngle)
      (by linarith [Real.pi_gt_three]) hle (not_lt.1 h)
    rw [cos_seamAngle, Real.cos_pi_sub] at this
    linarith

/-- Within `1/4` of a multiple of a whole turn the cosine is at least `7/8`. -/
theorem cos_band {u : ℝ} (hu : |u| ≤ 1 / 4) :
    7 / 8 ≤ Real.cos u ∧ Real.cos (Real.pi + u) ≤ -7 / 8 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  have := Real.one_sub_sq_div_two_le_cos (x := u)
  have hsq : u ^ 2 ≤ 1 / 16 := by nlinarith
  refine ⟨by linarith, ?_⟩
  rw [add_comm, Real.cos_add_pi]
  linarith

/-- The map of one turn of the meridian: `0` and `δ` go to the feet. -/
def bandAngle (δ f : ℝ) : ℝ :=
  if f = 0 then -seamAngle else if f < δ then (f / δ - 1 / 2) / 2
  else if f = δ then seamAngle else Real.pi + ((f - δ) / (1 - δ) - 1 / 2) / 2

/-- The band starts at the left seam. -/
theorem bandAngle_zero (δ : ℝ) : bandAngle δ 0 = -seamAngle := if_pos rfl

/-- The band reaches the right seam at its end place. -/
theorem bandAngle_self {δ : ℝ} (hδ : δ ≠ 0) : bandAngle δ δ = seamAngle := by
  rw [bandAngle, if_neg hδ, if_neg (lt_irrefl δ), if_pos rfl]

/-- Places before the end place have angles near zero. -/
theorem bandAngle_lower {δ f : ℝ} (h0 : 0 < f) (h : f < δ) :
    bandAngle δ f = (f / δ - 1 / 2) / 2 ∧ |(f / δ - 1 / 2) / 2| ≤ 1 / 4 := by
  refine ⟨by rw [bandAngle, if_neg h0.ne', if_pos h], abs_le.2 ?_⟩
  have := div_nonneg h0.le (h0.trans h).le
  have := (div_le_one (h0.trans h)).2 h.le
  constructor <;> linarith

/-- Places after the end place have angles near a half turn. -/
theorem bandAngle_upper {δ f : ℝ} (h0 : 0 < δ) (h : δ < f) (h1 : f < 1) :
    bandAngle δ f = Real.pi + ((f - δ) / (1 - δ) - 1 / 2) / 2 ∧
      |((f - δ) / (1 - δ) - 1 / 2) / 2| ≤ 1 / 4 := by
  refine ⟨by rw [bandAngle, if_neg (h0.trans h).ne', if_neg h.le.not_gt, if_neg h.ne'],
    abs_le.2 ?_⟩
  have := div_nonneg (show 0 ≤ f - δ by linarith) (show 0 ≤ 1 - δ by linarith)
  have := (div_le_one (show 0 < 1 - δ by linarith)).2 (show f - δ ≤ 1 - δ by linarith)
  constructor <;> linarith

/-- The map stays within one turn from the first foot. -/
theorem bandAngle_mem {δ f : ℝ} (hδ : 0 < δ) (hf : f ∈ Ico (0 : ℝ) 1) :
    -seamAngle ≤ bandAngle δ f ∧ bandAngle δ f < 2 * Real.pi - seamAngle := by
  obtain ⟨s1, s2⟩ := seamAngle_bounds
  rcases hf.1.eq_or_lt with h | h
  · rw [← h, bandAngle_zero]; constructor <;> linarith
  rcases lt_trichotomy f δ with h' | h' | h'
  · obtain ⟨e, he⟩ := bandAngle_lower h h'
    obtain ⟨a, b⟩ := abs_le.1 he
    rw [e]; constructor <;> linarith
  · rw [h', bandAngle_self hδ.ne']; constructor <;> linarith
  · obtain ⟨e, he⟩ := bandAngle_upper hδ h' hf.2
    obtain ⟨a, b⟩ := abs_le.1 he
    rw [e]; constructor <;> linarith

/-- The band angle increases with the place. -/
theorem strictMonoOn_bandAngle {δ : ℝ} (hδ : 0 < δ) :
    StrictMonoOn (bandAngle δ) (Ico 0 1) := by
  obtain ⟨s1, s2⟩ := seamAngle_bounds
  intro f hf g hg hfg
  have hg0 : 0 < g := lt_of_le_of_lt hf.1 hfg
  rcases hf.1.eq_or_lt with h | h
  · rw [← h, bandAngle_zero]
    rcases lt_trichotomy g δ with h' | h' | h'
    · obtain ⟨e, he⟩ := bandAngle_lower hg0 h'
      rw [e]; linarith [(abs_le.1 he).1]
    · rw [h', bandAngle_self hδ.ne']; linarith
    · obtain ⟨e, he⟩ := bandAngle_upper hδ h' hg.2
      rw [e]; linarith [(abs_le.1 he).1]
  rcases lt_trichotomy f δ with h' | h' | h'
  · obtain ⟨e, he⟩ := bandAngle_lower h h'
    rw [e]
    rcases lt_trichotomy g δ with k | k | k
    · rw [(bandAngle_lower hg0 k).1]
      have := (div_lt_div_iff_of_pos_right hδ).2 hfg
      linarith
    · rw [k, bandAngle_self hδ.ne']; linarith [(abs_le.1 he).2]
    · obtain ⟨e', he'⟩ := bandAngle_upper hδ k hg.2
      rw [e']; linarith [(abs_le.1 he').1, (abs_le.1 he).2]
  · obtain ⟨e, he⟩ := bandAngle_upper hδ (h' ▸ hfg) hg.2
    rw [h', bandAngle_self hδ.ne', e]; linarith [(abs_le.1 he).1]
  · rw [(bandAngle_upper hδ h' hf.2).1, (bandAngle_upper hδ (h'.trans hfg) hg.2).1]
    have := (div_lt_div_iff_of_pos_right (show 0 < 1 - δ by linarith [hf.2])).2
      (show f - δ < g - δ by linarith)
    linarith

/-- The map of the line that commutes with whole turns. -/
def turnAngle (δ u : ℝ) : ℝ := bandAngle δ (Int.fract u) + 2 * Real.pi * ⌊u⌋

/-- Whole places add whole turns. -/
theorem turnAngle_add_int (δ u : ℝ) (m : ℤ) :
    turnAngle δ (u + m) = turnAngle δ u + 2 * Real.pi * m := by
  rw [turnAngle, turnAngle, Int.fract_add_intCast, Int.floor_add_intCast]
  push_cast
  ring

/-- The angle increases with the place. -/
theorem strictMono_turnAngle {δ : ℝ} (hδ : 0 < δ) : StrictMono (turnAngle δ) := by
  intro u v huv
  have hu := bandAngle_mem hδ ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩
  have hv := bandAngle_mem hδ ⟨Int.fract_nonneg v, Int.fract_lt_one v⟩
  rcases (Int.floor_le_floor huv.le).eq_or_lt with h | h
  · have hfr : Int.fract u < Int.fract v := by
      rw [Int.fract, Int.fract, h]; linarith
    have := strictMonoOn_bandAngle hδ ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩
      ⟨Int.fract_nonneg v, Int.fract_lt_one v⟩ hfr
    rw [turnAngle, turnAngle, h]
    linarith
  · have : (⌊u⌋ : ℝ) + 1 ≤ ⌊v⌋ := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    rw [turnAngle, turnAngle]
    linarith

/-! ### The segment -/

/-- The slope of the segment. -/
def braidSlope (w : ℕ) (a : ℤ) (n : ℕ) : ℝ := a / n - 1 / (2 * n * (w + 1))

/-- The place of the end of the segment within its turn. -/
def endPlace (w : ℕ) (a : ℤ) (n : ℕ) : ℝ := Int.fract (w * braidSlope w a n)

/-- The meridian angle of the segment at its crossing `i`. -/
def crossingAngle (w : ℕ) (a : ℤ) (n : ℕ) (i : ℤ) : ℝ :=
  turnAngle (endPlace w a n) (i * braidSlope w a n)

variable {w : ℕ} {a : ℤ} {n : ℕ}

/-- The place of a crossing within its turn, from the residue. -/
theorem fract_mul_braidSlope (hn : 0 < n) {i : ℕ} (h0 : 0 < i) (hi : i ≤ w) :
    Int.fract (i * braidSlope w a n) = residue a n i / n - i / (2 * n * (w + 1)) ∧
      0 < Int.fract (i * braidSlope w a n) := by
  obtain ⟨q, hq⟩ := dvd_sub_residue hn a i
  obtain ⟨hr0, hrn⟩ := residue_mem hn a i
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < (i : ℝ) / (2 * n * (w + 1)) :=
    div_pos (by exact_mod_cast h0) (by positivity)
  have hlt : (i : ℝ) / (2 * n * (w + 1)) < 1 / n := by
    rw [div_lt_div_iff₀ (by positivity) hn']
    have : (i : ℝ) ≤ w := by exact_mod_cast hi
    nlinarith
  have e : (i : ℝ) * braidSlope w a n =
      ((residue a n i : ℝ) / n - i / (2 * n * (w + 1))) + (q : ℤ) := by
    have hqR : (i : ℝ) * a - residue a n i = n * q := by exact_mod_cast hq
    rw [braidSlope]
    field_simp
    linear_combination 2 * ((w : ℝ) + 1) * hqR
  have h1 : 1 / (n : ℝ) ≤ residue a n i / n :=
    (div_le_div_iff_of_pos_right hn').2 (by exact_mod_cast hr0)
  have h2 : (residue a n i : ℝ) / n ≤ 1 := (div_le_one hn').2 (by exact_mod_cast hrn)
  have hf : Int.fract ((residue a n i : ℝ) / n - i / (2 * n * (w + 1))) =
      (residue a n i : ℝ) / n - i / (2 * n * (w + 1)) :=
    Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
  rw [e, Int.fract_add_intCast, hf]
  exact ⟨rfl, by linarith⟩

/-- The end place is inside one period. -/
theorem endPlace_mem (hw : 0 < w) (hn : 0 < n) :
    0 < endPlace w a n ∧ endPlace w a n < 1 :=
  ⟨(fract_mul_braidSlope hn hw le_rfl).2, Int.fract_lt_one _⟩

/-- No nonzero shift by fewer than `w` crossings is a whole number of turns. -/
theorem mul_braidSlope_ne_int (hn : 0 < n) {i : ℤ} (h0 : i ≠ 0) (hi : i.natAbs ≤ w) (m : ℤ) :
    (i : ℝ) * braidSlope w a n ≠ m := by
  intro h
  have hpos := (fract_mul_braidSlope (a := a) hn (Int.natAbs_pos.2 h0) hi).2
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · rw [Int.natAbs_natCast, show ((j : ℕ) : ℝ) * braidSlope w a n = (m : ℤ) by exact_mod_cast h,
      Int.fract_intCast] at hpos
    exact lt_irrefl _ hpos
  · rw [Int.natAbs_neg, Int.natAbs_natCast,
      show ((j : ℕ) : ℝ) * braidSlope w a n = ((-m : ℤ) : ℝ) by push_cast at h ⊢; linarith,
      Int.fract_intCast] at hpos
    exact lt_irrefl _ hpos

/-- The whole turns at the end of the segment are `longitudeTurns`. -/
theorem floor_mul_braidSlope (hw : 0 < w) (hn : 0 < n) :
    ⌊(w : ℝ) * braidSlope w a n⌋ = longitudeTurns w a n := by
  obtain ⟨hf, -⟩ := fract_mul_braidSlope (a := a) hn hw le_rfl
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hL : (longitudeTurns w a n : ℝ) * n = w * a - residue a n w := by
    exact_mod_cast Int.ediv_mul_cancel (dvd_sub_residue hn a w)
  have h := Int.floor_add_fract ((w : ℝ) * braidSlope w a n)
  rw [hf, braidSlope] at h
  rw [← braidSlope] at h
  generalize hX : (⌊(w : ℝ) * braidSlope w a n⌋ : ℝ) = X at h
  rw [braidSlope] at h
  field_simp at h
  have hne : (n : ℝ) * (2 * ((w : ℝ) + 1)) ≠ 0 := mul_ne_zero hn' (by positivity)
  have : X = longitudeTurns w a n := mul_right_cancel₀ hne (by
    linear_combination h - 2 * ((w : ℝ) + 1) * hL)
  exact_mod_cast hX.trans this

/-- The first crossing is at the left seam. -/
theorem crossingAngle_zero : crossingAngle w a n 0 = -seamAngle := by
  simp [crossingAngle, turnAngle, bandAngle_zero]

/-- The last crossing is at the right seam, some turns on. -/
theorem crossingAngle_last (hw : 0 < w) (hn : 0 < n) :
    crossingAngle w a n w = seamAngle + 2 * Real.pi * longitudeTurns w a n := by
  rw [crossingAngle, turnAngle, Int.cast_natCast, ← endPlace,
    bandAngle_self (endPlace_mem hw hn).1.ne', floor_mul_braidSlope hw hn]

/-- **The angle is near the rim exactly at the outer passes.** -/
theorem crossingAngle_spec (hn : 0 < n) {i : ℕ} (h0 : 0 < i) (hi : i < w) :
    (residue a n i < residue a n w → 7 / 8 ≤ Real.cos (crossingAngle w a n i)) ∧
      (¬ residue a n i < residue a n w → Real.cos (crossingAngle w a n i) ≤ -7 / 8) := by
  have hw : 0 < w := h0.trans hi
  obtain ⟨hfi, hi0⟩ := fract_mul_braidSlope (a := a) hn h0 hi.le
  obtain ⟨hfw, hw0⟩ := fract_mul_braidSlope (a := a) hn hw le_rfl
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set E := 1 / (2 * (n : ℝ) * (w + 1)) with hE
  have hE0 : 0 < E := by positivity
  have hwE : (w : ℝ) * E < 1 / n := by
    rw [hE, mul_one_div, div_lt_div_iff₀ (by positivity) hn']; nlinarith
  have hiw : (i : ℝ) * E < w * E := mul_lt_mul_of_pos_right (by exact_mod_cast hi) hE0
  rw [← mul_one_div (i : ℝ) (2 * (n : ℝ) * (w + 1)), ← hE] at hfi
  rw [← mul_one_div (w : ℝ) (2 * (n : ℝ) * (w + 1)), ← hE] at hfw
  have hcos : Real.cos (crossingAngle w a n i) =
      Real.cos (bandAngle (endPlace w a n) (Int.fract (i * braidSlope w a n))) := by
    rw [crossingAngle, turnAngle, Int.cast_natCast, mul_comm (2 * Real.pi),
      Real.cos_add_int_mul_two_pi]
  rw [hcos]
  constructor
  · intro h
    have : Int.fract (i * braidSlope w a n) < endPlace w a n := by
      have h' := (div_le_div_iff_of_pos_right hn').2
        (show (residue a n i : ℝ) + 1 ≤ residue a n w by exact_mod_cast h)
      rw [add_div] at h'
      have : 0 ≤ (i : ℝ) * E := by positivity
      rw [endPlace, hfi, hfw]
      linarith
    obtain ⟨e, he⟩ := bandAngle_lower hi0 this
    rw [e]
    exact (cos_band he).1
  · intro h
    have : endPlace w a n < Int.fract (i * braidSlope w a n) := by
      have h' := (div_le_div_iff_of_pos_right hn').2
        (show (residue a n w : ℝ) ≤ residue a n i by exact_mod_cast (not_lt.1 h))
      rw [endPlace, hfi, hfw]
      linarith
    obtain ⟨e, he⟩ := bandAngle_upper (endPlace_mem (a := a) hw hn).1 this (Int.fract_lt_one _)
    rw [e]
    exact (cos_band he).2

end FloerLinks.Greene.SolidTorusBraid

end
