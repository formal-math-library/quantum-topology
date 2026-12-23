/-
Heights made linear near both ends of an interval.
-/
import Canon.Lemmas.Knot.TangleClosure.Interval

/-!
# A height made linear near its ends

A height from `0` to `1` whose slope is at least `q` near both ends is replaced there by the lines
of slope `q`.  It stays increasing near the ends and is unchanged in the middle.

## Main results

* `Knot.blendHeight`: the new height.
* `Knot.SlopeZone`: the hypotheses, which the reflection of `[0, 1]` keeps.
* `Knot.SlopeZone.derivWithin_blend_pos`: the new height increases near the bottom.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Knot

/-- The height `h` replaced by the lines of slope `q` within `2 ε` of the ends. -/
def blendHeight (ε q : ℝ) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  h s + cutoff (2 * ε) (3 * ε) s * (q * s - h s) +
    cutoff (2 * ε) (3 * ε) (1 - s) * (1 - q * (1 - s) - h s)

/-- The height reflected in both coordinates. -/
def reflectHeight (h : ℝ → ℝ) (s : ℝ) : ℝ := 1 - h (1 - s)

/-- The new height commutes with the reflection. -/
theorem blendHeight_reflectHeight (ε q : ℝ) (h : ℝ → ℝ) (s : ℝ) :
    blendHeight ε q (reflectHeight h) s = 1 - blendHeight ε q h (1 - s) := by
  simp only [blendHeight, reflectHeight, sub_sub_cancel]
  ring

/-- A height from `0` to `1` that stays between them inside and has slope at least `q` within `η`
of both ends, with the blending zones inside. -/
structure SlopeZone (ε η q : ℝ) (h : ℝ → ℝ) : Prop where
  eps_pos : 0 < ε
  eps_lt : 3 * ε < η
  zone_le : η ≤ 1 / 4
  slope_pos : 0 < q
  diff : DifferentiableOn ℝ h (Icc 0 1)
  at_zero : h 0 = 0
  at_one : h 1 = 1
  mem : ∀ s ∈ Ioo (0 : ℝ) 1, h s ∈ Ioo (0 : ℝ) 1
  bottom : ∀ s ∈ Icc (0 : ℝ) η, q ≤ derivWithin h (Icc 0 1) s
  top : ∀ s ∈ Icc (1 - η) 1, q ≤ derivWithin h (Icc 0 1) s

namespace SlopeZone

variable {ε η q : ℝ} {h : ℝ → ℝ} (Z : SlopeZone ε η q h)

include Z

/-- The reflection keeps the hypotheses. -/
theorem flip : SlopeZone ε η q (reflectHeight h) := by
  have hmap : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (reflectHeight h)
      (derivWithin h (Icc 0 1) (1 - s)) (Icc 0 1) s := fun s hs => by
    have hc := (Z.diff _ (hmap hs)).hasDerivWithinAt.comp s
      (((hasDerivAt_id' s).const_sub 1).hasDerivWithinAt) hmap
    exact (hc.const_sub 1).congr_deriv (by simp)
  have hη1 : η ≤ 1 := by linarith [Z.zone_le]
  refine ⟨Z.eps_pos, Z.eps_lt, Z.zone_le, Z.slope_pos, fun s hs => (hd s hs).differentiableWithinAt,
    by simp [reflectHeight, Z.at_one], by simp [reflectHeight, Z.at_zero], fun s hs => ?_, fun s hs => ?_,
    fun s hs => ?_⟩
  · have := Z.mem (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact ⟨by simp only [reflectHeight]; linarith [this.2], by simp only [reflectHeight]; linarith [this.1]⟩
  · have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hη1⟩
    rw [(hd s hsI).derivWithin (uniqueDiffOn_Icc zero_lt_one s hsI)]
    exact Z.top _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    rw [(hd s hsI).derivWithin (uniqueDiffOn_Icc zero_lt_one s hsI)]
    exact Z.bottom _ ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- The upper cut-off vanishes in the lower half. -/
theorem cutoff_one_sub {s : ℝ} (hs : s ≤ 1 / 2) : cutoff (2 * ε) (3 * ε) (1 - s) = 0 :=
  cutoff_of_ge (by linarith [Z.eps_pos]) (by linarith [Z.eps_lt, Z.zone_le])

/-- In the lower half only the lower line enters. -/
theorem blend_of_le_half {s : ℝ} (hs : s ≤ 1 / 2) :
    blendHeight ε q h s = h s + cutoff (2 * ε) (3 * ε) s * (q * s - h s) := by
  simp [blendHeight, Z.cutoff_one_sub hs]

/-- Up to `2 ε` the new height is the line. -/
theorem blend_of_le {s : ℝ} (hs : s ≤ 2 * ε) : blendHeight ε q h s = q * s := by
  rw [Z.blend_of_le_half (by linarith [Z.eps_lt, Z.zone_le, Z.eps_pos]),
    cutoff_of_le (by linarith [Z.eps_pos]) hs]
  ring

/-- In the middle nothing changes. -/
theorem blend_of_mem {s : ℝ} (hs : 3 * ε ≤ s) (hs' : s ≤ 1 - 3 * ε) :
    blendHeight ε q h s = h s := by
  have he : 2 * ε < 3 * ε := by linarith [Z.eps_pos]
  simp [blendHeight, cutoff_of_ge he hs, cutoff_of_ge he (show 3 * ε ≤ 1 - s by linarith)]

/-- In the lower zone the line lies below the height. -/
theorem line_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) η) : q * s ≤ h s := by
  have hη1 : η ≤ 1 := by linarith [Z.zone_le]
  have hsub : Icc (0 : ℝ) η ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hη1
  have hmain : q * (s - 0) ≤ h s - h 0 := by
    refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 η) (Z.diff.continuousOn.mono hsub)
      (fun x hx => ?_) (fun x hx => ?_) 0 ⟨le_rfl, hs.1.trans hs.2⟩ s hs hs.1 <;>
    rw [interior_Icc] at hx
    · exact ((Z.diff x (hsub (Ioo_subset_Icc_self hx))).differentiableAt
        (Icc_mem_nhds hx.1 (by linarith [hx.2]))).differentiableWithinAt
    · rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 (show x < 1 by linarith [hx.2]))]
      exact Z.bottom x (Ioo_subset_Icc_self hx)
  simpa [Z.at_zero] using hmain

/-- In the lower half the new height is at most the old one. -/
theorem blend_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) : blendHeight ε q h s ≤ h s := by
  rw [Z.blend_of_le_half hs.2]
  rcases le_total s η with hη | hη
  · nlinarith [(cutoff_mem_Icc (2 * ε) (3 * ε) s).1, Z.line_le ⟨hs.1, hη⟩]
  · rw [cutoff_of_ge (by linarith [Z.eps_pos]) (by linarith [Z.eps_lt])]
    linarith

/-- The new height stays strictly between `0` and `1` in the lower half. -/
theorem blend_mem_Ioo_of_le_half {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    blendHeight ε q h s ∈ Ioo (0 : ℝ) 1 := by
  have hh := Z.mem s ⟨hs, by linarith⟩
  refine ⟨?_, (Z.blend_le ⟨hs.le, hs'⟩).trans_lt hh.2⟩
  rw [Z.blend_of_le_half hs']
  have hc := cutoff_mem_Icc (2 * ε) (3 * ε) s
  rcases hc.2.eq_or_lt with h1 | h1
  · rw [h1]; nlinarith [Z.slope_pos]
  · nlinarith [mul_nonneg hc.1 (mul_pos Z.slope_pos hs).le, mul_pos (sub_pos.2 h1) hh.1]

/-- The new height stays strictly between `0` and `1` inside. -/
theorem blend_mem_Ioo {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    blendHeight ε q h s ∈ Ioo (0 : ℝ) 1 := by
  rcases le_total s (1 / 2) with h' | h'
  · exact Z.blend_mem_Ioo_of_le_half hs.1 h'
  · have := Z.flip.blend_mem_Ioo_of_le_half (s := 1 - s) (by linarith [hs.2]) (by linarith)
    rw [blendHeight_reflectHeight, sub_sub_cancel] at this
    exact ⟨by linarith [this.2], by linarith [this.1]⟩

/-- The new height has positive slope in the lower zone. -/
theorem hasDerivWithinAt_blend {s : ℝ} (hs : s ∈ Icc (0 : ℝ) η) :
    ∃ d, 0 < d ∧ HasDerivWithinAt (blendHeight ε q h) d (Icc 0 1) s := by
  have hη1 : η ≤ 1 := by linarith [Z.zone_le]
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hη1⟩
  set d := derivWithin h (Icc 0 1) s with hd
  set e := deriv (cutoff (2 * ε) (3 * ε)) s with he
  set c := cutoff (2 * ε) (3 * ε) s with hc
  have hh : HasDerivWithinAt h d (Icc 0 1) s := (Z.diff s hsI).hasDerivWithinAt
  have hcd : HasDerivAt (cutoff (2 * ε) (3 * ε)) e s :=
    ((contDiff_cutoff _ _).differentiable (by simp) s).hasDerivAt
  have hnear : blendHeight ε q h =ᶠ[𝓝[Icc 0 1] s]
      fun x => h x + cutoff (2 * ε) (3 * ε) x * (q * x - h x) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show s < 1 / 2 by linarith [hs.2, Z.zone_le]))] with x hx
    exact Z.blend_of_le_half hx.le
  refine ⟨d + (e * (q * s - h s) + c * (q - d)), ?_, ?_⟩
  · have hdq := Z.bottom s hs
    have he' : 0 ≤ e * (q * s - h s) := mul_nonneg_of_nonpos_of_nonpos
      (deriv_cutoff_nonpos (by linarith [Z.eps_pos]) s) (sub_nonpos.2 (Z.line_le hs))
    have hcI := cutoff_mem_Icc (2 * ε) (3 * ε) s
    rw [← hd] at hdq
    nlinarith [Z.slope_pos, hcI.1, hcI.2]
  · refine HasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ hnear hsI
    refine (hh.add (hcd.hasDerivWithinAt.mul
      (((hasDerivWithinAt_id s _).const_mul q).sub hh))).congr_deriv ?_
    simp [hc]

/-- The new height has positive slope in the lower zone. -/
theorem derivWithin_blend_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) η) :
    0 < derivWithin (blendHeight ε q h) (Icc 0 1) s := by
  obtain ⟨d, hd, hd'⟩ := Z.hasDerivWithinAt_blend hs
  rwa [hd'.derivWithin (uniqueDiffOn_Icc zero_lt_one s ⟨hs.1, by linarith [hs.2, Z.zone_le]⟩)]

/-- The new height is strictly increasing in the lower zone. -/
theorem strictMonoOn_blend : StrictMonoOn (blendHeight ε q h) (Icc 0 η) := by
  have hη1 : η ≤ 1 := by linarith [Z.zone_le]
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 η) (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨d, -, hd⟩ := Z.hasDerivWithinAt_blend hx
    exact hd.continuousWithinAt.mono (Icc_subset_Icc le_rfl hη1)
  · rw [interior_Icc] at hx
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 (show x < 1 by linarith [hx.2]))]
    exact Z.derivWithin_blend_pos (Ioo_subset_Icc_self hx)

/-- The new height is strictly increasing in the upper zone. -/
theorem strictMonoOn_blend_top : StrictMonoOn (blendHeight ε q h) (Icc (1 - η) 1) := by
  intro a ha b hb hab
  have := Z.flip.strictMonoOn_blend (a := 1 - b) ⟨by linarith [hb.2], by linarith [hb.1]⟩
    (b := 1 - a) ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
  rw [blendHeight_reflectHeight, blendHeight_reflectHeight, sub_sub_cancel, sub_sub_cancel] at this
  linarith

/-- The new height has positive slope in the upper zone. -/
theorem derivWithin_blend_pos_top {s : ℝ} (hs : s ∈ Icc (1 - η) 1) :
    0 < derivWithin (blendHeight ε q h) (Icc 0 1) s := by
  obtain ⟨d, hd, hd'⟩ :=
    Z.flip.hasDerivWithinAt_blend (s := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1, Z.zone_le], hs.2⟩
  have hmap : MapsTo (fun x : ℝ => 1 - x) (Icc 0 1) (Icc 0 1) := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hc := (hd'.comp s ((hasDerivAt_id' s).const_sub 1).hasDerivWithinAt hmap).const_sub 1
  have heq : HasDerivWithinAt (blendHeight ε q h) d (Icc 0 1) s := by
    refine (hc.congr_of_eventuallyEq_of_mem ?_ hsI).congr_deriv (by simp)
    exact Eventually.of_forall fun x => by
      simp [blendHeight_reflectHeight]
  rwa [heq.derivWithin (uniqueDiffOn_Icc zero_lt_one s hsI)]

end SlopeZone

end Knot
