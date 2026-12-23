/-
Lemmas only: a longitude that winds about the meridian and unwinds again.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Triple

/-!
# A longitude wound without a change of the framing

The longitude of a winding frame makes three turns about the meridian below the height `1 / 2` of
its band and takes them back above.  The second turn is next to the core, so that the two basepoints
of the frame lie between turns, on the two sides of the core.

## Main definitions

* `FloerAnalysis.Surgery.loopTurns`, `loopShift`: the turns and the shift.
* `FloerAnalysis.Surgery.WindingFrame.zeroFamily`: the circles of the zero surgery.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.isWoundProfile_loopShift`: it is a profile of every frame.
* `FloerAnalysis.Surgery.WindingFrame.notMem_loopShift`: the middle radius is between turns.
* `FloerAnalysis.Surgery.exists_loopTurns_eq`: the turns on the way to the core.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Real Manifold3

noncomputable section

namespace FloerAnalysis.Surgery

/-- The turns made up to the height `t`: three of them at the height `1 / 2`, none left at
`7 / 8`. -/
def loopTurns (t : ℝ) : ℝ :=
  windingTurns (1 / 2) (1 / 4) 1 1 t - 3 * smoothStep (1 / 2) (7 / 8) t

/-- The shift with these turns. -/
def loopShift (t : ℝ) : ℝ :=
  -(2 * π * loopTurns t)

/-- The turns are smooth. -/
theorem contDiff_loopTurns : ContDiff ℝ ∞ loopTurns :=
  (contDiff_windingTurns _ _ _ _).sub (contDiff_const.mul (contDiff_smoothStep _ _))

/-- Up to the height `1 / 2` the turns are those of the winding curve. -/
theorem loopTurns_of_le {t : ℝ} (ht : t ≤ 1 / 2) :
    loopTurns t = windingTurns (1 / 2) (1 / 4) 1 1 t := by
  rw [loopTurns, smoothStep_of_le (by norm_num) ht, mul_zero, sub_zero]

/-- From there on they are taken back. -/
theorem loopTurns_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) :
    loopTurns t = 3 * (1 - smoothStep (1 / 2) (7 / 8) t) := by
  rw [loopTurns, WindingFrame.isMiddle.windingTurns_of_ge 1 1 ht]
  push_cast
  ring

/-- Outside the band of height `7 / 8` there are no turns. -/
theorem loopTurns_eq_zero {t : ℝ} (ht : 7 / 8 ≤ |t|) : loopTurns t = 0 := by
  rcases le_abs'.1 ht with h | h
  · rw [loopTurns_of_le (by linarith), WindingFrame.isMiddle.windingTurns_of_le 1 1 (by linarith)]
  · rw [loopTurns_of_ge (by linarith), smoothStep_of_ge (by norm_num) h, sub_self, mul_zero]

/-- In the middle of the band the turns are between one and two. -/
theorem loopTurns_mem_middle {t : ℝ} (ht : |t| ≤ 1 / 4) : loopTurns t ∈ Ioo (1 : ℝ) 2 := by
  have h := WindingFrame.isMiddle.windingTurns_mem_middle 1 1 (abs_le.1 ht)
  rw [loopTurns_of_le (by linarith [(abs_le.1 ht).2])]
  exact ⟨by simpa using h.1, by have := h.2; norm_num at this; exact this⟩

/-- Below the height `1 / 2` turns are made. -/
theorem deriv_loopTurns_pos {t : ℝ} (ht : t ∈ Ioo (-(1 / 2)) (1 / 2)) :
    0 < deriv loopTurns t := by
  have e : loopTurns =ᶠ[𝓝 t] windingTurns (1 / 2) (1 / 4) 1 1 := by
    filter_upwards [Iio_mem_nhds ht.2] with r hr
    exact loopTurns_of_le (le_of_lt hr)
  rw [e.deriv_eq]
  exact WindingFrame.isMiddle.deriv_windingTurns_pos 1 1 ht

/-- They are taken back above it. -/
theorem deriv_loopTurns_neg {t : ℝ} (ht : t ∈ Ioo (1 / 2) (7 / 8)) : deriv loopTurns t < 0 := by
  have e : loopTurns =ᶠ[𝓝 t] fun t => 3 * (1 - smoothStep (1 / 2) (7 / 8) t) := by
    filter_upwards [Ioi_mem_nhds ht.1] with r hr
    exact loopTurns_of_ge (le_of_lt hr)
  have hd := ((contDiff_smoothStep (1 / 2) (7 / 8)).differentiable (by simp)) t
  rw [e.deriv_eq, deriv_const_mul _ (hd.const_sub 1), deriv_const_sub]
  linarith [deriv_smoothStep_pos ht.1 ht.2]

/-- The turns increase strictly below the height `1 / 2`. -/
theorem strictMonoOn_loopTurns : StrictMonoOn loopTurns (Icc (-(1 / 2)) (1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_loopTurns.continuous.continuousOn
    fun t ht => deriv_loopTurns_pos (by rwa [interior_Icc] at ht)

/-- Between the heights `-1 / 2` and `1 / 2` there are less than three turns. -/
theorem loopTurns_mem {t : ℝ} (ht : t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    loopTurns t ∈ Ioo (0 : ℝ) 3 := by
  have h0 : loopTurns (-(1 / 2)) = 0 := by
    rw [loopTurns_of_le (by norm_num), WindingFrame.isMiddle.windingTurns_of_le 1 1 le_rfl]
  have h1 : loopTurns (1 / 2) = 3 := by
    rw [loopTurns_of_ge le_rfl, smoothStep_of_le (by norm_num) le_rfl]
    norm_num
  have hs := Ioo_subset_Icc_self ht
  exact ⟨h0 ▸ strictMonoOn_loopTurns (left_mem_Icc.2 (by norm_num)) hs ht.1,
    h1 ▸ strictMonoOn_loopTurns hs (right_mem_Icc.2 (by norm_num)) ht.2⟩

/-- **The turns on the way to the core.**  All numbers between zero and three are taken below the
height `1 / 2`. -/
theorem exists_loopTurns_eq {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 3) :
    ∃ t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), loopTurns t = v := by
  obtain ⟨t, ⟨ht, e⟩, -⟩ := WindingFrame.isMiddle.existsUnique_windingTurns_eq 1 1 (v := v)
    ⟨hv.1, by push_cast; linarith [hv.2]⟩
  exact ⟨t, ht, by rw [loopTurns_of_le ht.2.le, e]⟩

/-- The shift is trivial outside the band of height `7 / 8`. -/
theorem isShift_loopShift : IsShift (7 / 8) loopShift :=
  ⟨by norm_num, (contDiff_const.mul contDiff_loopTurns).neg, fun t ht => ⟨0, by
    simp [loopShift, loopTurns_eq_zero ht]⟩⟩

/-- The derivative of the shift. -/
theorem deriv_loopShift (t : ℝ) : deriv loopShift t = -(2 * π * deriv loopTurns t) :=
  (((contDiff_loopTurns.differentiable (by simp) t).hasDerivAt.const_mul (2 * π)).neg).deriv

/-- Where the turns are not whole the shift is steep. -/
theorem deriv_loopShift_ne_zero {t : ℝ} (h : ∀ k : ℕ, loopTurns t ≠ k) :
    deriv loopShift t ≠ 0 := by
  have h0 : -(1 / 2) < t := by
    by_contra! hle
    exact h 0 (by rw [loopTurns_of_le (by linarith),
      WindingFrame.isMiddle.windingTurns_of_le 1 1 hle, Nat.cast_zero])
  have h1 : t < 7 / 8 := by
    by_contra! hle
    exact h 0 (by rw [loopTurns_eq_zero (hle.trans (le_abs_self t)), Nat.cast_zero])
  rw [deriv_loopShift]
  refine neg_ne_zero.2 (mul_ne_zero Real.two_pi_pos.ne' ?_)
  rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
  · exact (deriv_loopTurns_pos ⟨h0, ht⟩).ne'
  · exact absurd (by rw [loopTurns_of_ge le_rfl, smoothStep_of_le (by norm_num) le_rfl]; norm_num)
      (h 3)
  · exact (deriv_loopTurns_neg ⟨ht, h1⟩).ne

namespace WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)

/-- **The shift is a profile of every frame.** -/
theorem isWoundProfile_loopShift : F.IsWoundProfile (7 / 8) loopShift := by
  refine ⟨isShift_loopShift, fun i t _ h => deriv_loopShift_ne_zero fun k hk => ?_, fun i h => ?_⟩
  · refine F.level_ne i h (-(2 * k)) ?_
    rw [loopShift, hk]
    push_cast
    ring
  · refine F.level_ne i h (-3) ?_
    rw [loopShift, loopTurns_of_le (by norm_num), windingTurns_zero]
    push_cast
    ring

/-- **The middle of the radius of the longitude is between turns.** -/
theorem notMem_loopShift {t : ℝ} (ht : |t| ≤ 1 / 4) :
    F.band F.μ (F.s₀, t) ∉ circleSet (F.wound loopShift) := by
  intro h
  obtain ⟨k, hk⟩ := (F.band_mem_wound_iff isShift_loopShift (p := (F.s₀, t))
    (ht.trans_lt (by norm_num))).1 h
  obtain ⟨h1, h2⟩ := loopTurns_mem_middle ht
  simp only [loopShift] at hk
  have hv : loopTurns t = k := by
    have : (loopTurns t - k) * (2 * π) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right Real.two_pi_pos.ne')
  rw [hv] at h1 h2
  have h3 : (1 : ℤ) < k := by exact_mod_cast h1
  have h4 : k < 2 := by exact_mod_cast h2
  omega

/-- The circles of the zero surgery: the longitude, so wound, and the translates of the other cores,
all of them run through backwards. -/
def zeroFamily (j : Fin d) : Circle → S :=
  F.wound loopShift j ∘ Inv.inv

/-- As sets they are the circles of the wound family. -/
theorem range_zeroFamily (j : Fin d) : range (F.zeroFamily j) = range (F.wound loopShift j) :=
  inv_surjective.range_comp _

/-- Their union is that of the wound family. -/
theorem circleSet_zeroFamily : circleSet F.zeroFamily = circleSet (F.wound loopShift) :=
  iUnion_congr F.range_zeroFamily

end WindingFrame

end FloerAnalysis.Surgery

end
