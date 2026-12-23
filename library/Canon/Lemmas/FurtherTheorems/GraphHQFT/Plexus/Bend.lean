/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Slide
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The square bent

A homeomorphism of the plane bends the segments from the middle of the unit square to its bottom and
top, so that they arrive there straight.  It fixes all points that are not inside the square.

## Main definitions

* `FurtherTheorems.GraphHQFT.Slide.bend`: the homeomorphism.
* `FurtherTheorems.GraphHQFT.Slide.ways`: the bent segments.
* `FurtherTheorems.GraphHQFT.Slide.bentSlide`: the push off the square along the ways.

## Main results

* `FurtherTheorems.GraphHQFT.Slide.bend_image_segment`: a way, as a curve.
-/

open Set Topology RibbonGraphB Filter

noncomputable section

namespace FurtherTheorems.GraphHQFT.Slide

/-- The map `bend` on a horizontal line at distance `v` from the middle. -/
def bendLine (v x : ℝ) : ℝ :=
  x * (2 - min 1 (2 * max |x| v))

theorem bendLine_neg (v x : ℝ) : bendLine v (-x) = -bendLine v x := by
  simp [bendLine]

theorem bendLine_lt {v x y : ℝ} (hx : 0 ≤ x) (h : x < y) : bendLine v x < bendLine v y := by
  have hy := hx.trans h.le
  simp only [bendLine, abs_of_nonneg hx, abs_of_nonneg hy]
  rcases min_cases 1 (2 * max x v) with h₁ | h₁ <;>
    rcases min_cases 1 (2 * max y v) with h₂ | h₂ <;> rcases max_cases x v with h₃ | h₃ <;>
    rcases max_cases y v with h₄ | h₄ <;> rw [h₁.1, h₂.1] <;> nlinarith

theorem strictMono_bendLine (v : ℝ) : StrictMono (bendLine v) := by
  intro x y h
  have h₀ : bendLine v 0 = 0 := by simp [bendLine]
  rcases le_or_gt 0 x with hx | hx
  · exact bendLine_lt hx h
  rcases le_or_gt y 0 with hy | hy
  · have := bendLine_lt (v := v) (neg_nonneg.2 hy) (neg_lt_neg h)
    rw [bendLine_neg, bendLine_neg] at this
    exact neg_lt_neg_iff.1 this
  · have h₁ := bendLine_lt (v := v) le_rfl (neg_pos.2 hx)
    have h₂ := bendLine_lt (v := v) le_rfl hy
    rw [bendLine_neg] at h₁
    linarith

theorem surjective_bendLine (v : ℝ) : Function.Surjective (bendLine v) := by
  have h {x : ℝ} (hx : 1 ≤ |x|) : bendLine v x = x := by
    have : 1 ≤ 2 * max |x| v := by linarith [le_max_left |x| v]
    rw [bendLine, min_eq_left this]
    ring
  refine Continuous.surjective (by unfold bendLine; fun_prop)
    (tendsto_id.congr' ?_) (tendsto_id.congr' ?_)
  · filter_upwards [eventually_ge_atTop 1] with x hx
    exact (h (hx.trans (le_abs_self x))).symm
  · filter_upwards [eventually_le_atBot (-1)] with x hx
    exact (h ((le_neg.1 hx).trans (neg_le_abs x))).symm

/-- The map `bend`. -/
def bendMap (q : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 2 + (q.1 - 1 / 2) * (2 - min 1 (size q)), q.2)

theorem bendMap_eq (q : ℝ × ℝ) : bendMap q = (1 / 2 + bendLine |q.2 - 1 / 2| (q.1 - 1 / 2), q.2) :=
  rfl

theorem bendMap_of_one_le {q : ℝ × ℝ} (h : 1 ≤ size q) : bendMap q = q := by
  rw [bendMap, min_eq_left h]
  exact Prod.ext (by ring) rfl

theorem continuous_bendMap : Continuous bendMap := by
  have := continuous_size
  unfold bendMap
  fun_prop

theorem bijective_bendMap : Function.Bijective bendMap := by
  constructor
  · intro q r h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    rw [bendMap_eq, bendMap_eq] at h₁ h₂
    have h₂ : q.2 = r.2 := h₂
    have h₁ : bendLine |q.2 - 1 / 2| (q.1 - 1 / 2) = bendLine |r.2 - 1 / 2| (r.1 - 1 / 2) :=
      add_left_cancel h₁
    rw [h₂] at h₁
    exact Prod.ext (sub_left_injective ((strictMono_bendLine _).injective h₁)) h₂
  · intro q
    obtain ⟨x, hx⟩ := surjective_bendLine |q.2 - 1 / 2| (q.1 - 1 / 2)
    refine ⟨(1 / 2 + x, q.2), ?_⟩
    rw [bendMap_eq]
    refine Prod.ext ?_ rfl
    change 1 / 2 + bendLine |q.2 - 1 / 2| (1 / 2 + x - 1 / 2) = q.1
    rw [add_sub_cancel_left, hx]
    ring

/-- The homeomorphism that **bends** the segments from the middle of the square to its bottom and
top. -/
def bend : ℝ × ℝ ≃ₜ ℝ × ℝ :=
  IsHomeomorph.homeomorph bendMap <| isHomeomorph_iff_continuous_isClosedMap_bijective.2
    ⟨continuous_bendMap, (isProperMap_iff_tendsto_cocompact.2 ⟨continuous_bendMap, by
      refine tendsto_id.congr' ?_
      filter_upwards [(isCompact_closedBall mid (1 / 2)).compl_mem_cocompact] with q hq
      rw [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] at hq
      have h : 1 ≤ size q := by
        rw [size]
        linarith
      exact (bendMap_of_one_le h).symm⟩).isClosedMap, bijective_bendMap⟩

theorem bend_apply (q : ℝ × ℝ) :
    bend q = (1 / 2 + (q.1 - 1 / 2) * (2 - min 1 (size q)), q.2) :=
  rfl

/-- Points that are not inside the square are fixed. -/
theorem bend_of_one_le {q : ℝ × ℝ} (h : 1 ≤ size q) : bend q = q :=
  bendMap_of_one_le h

theorem bend_mid : bend mid = mid := by
  simp [bend_apply, mid]

/-- The square goes to itself. -/
theorem size_bend_le_one_iff {q : ℝ × ℝ} : size (bend q) ≤ 1 ↔ size q ≤ 1 := by
  constructor
  · intro h
    by_contra! h'
    rw [bend_of_one_le h'.le] at h
    exact h'.not_ge h
  · intro h
    by_contra! h'
    rw [bend.injective (bend_of_one_le h'.le)] at h'
    exact h'.not_ge h

/-- The images of the **segments** from the middle to the bottom and top. -/
theorem bend_image_segment {ι : Type*} {p : ι → ℝ × Bool} {i : ι} (hi : (p i).1 ∈ Icc (0 : ℝ) 1) :
    bend '' segment ℝ mid (spot p i) =
      (fun t : ℝ => (AffineMap.lineMap (1 / 2) (p i).1 (t * (2 - t)),
        AffineMap.lineMap (1 / 2) (level (p i).2) t)) '' Icc 0 1 := by
  rw [segment_eq_image_lineMap, image_image]
  refine image_congr fun t ht => ?_
  have hs : size (AffineMap.lineMap mid (spot p i) t) = t := by
    have h : |level (p i).2 - 1 / 2| = 1 / 2 := by
      cases (p i).2 <;> norm_num [level, abs_of_nonneg]
    have h' : |(p i).1 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hi.1], by linarith [hi.2]⟩
    rw [AffineMap.lineMap_apply, size, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg ht.1, Prod.norm_def]
    change 2 * (t * max |(p i).1 - 1 / 2| |level (p i).2 - 1 / 2|) = t
    rw [h, max_eq_right h']
    ring
  rw [bend_apply, hs, min_eq_right ht.2]
  refine Prod.ext ?_ ?_
  · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul, mid, spot,
      Prod.fst_add, Prod.smul_fst, Prod.fst_sub]
    ring
  · simp [AffineMap.lineMap_apply, mid, spot]

section Push

variable {ι : Type*} (p : ι → ℝ × Bool)

/-- The **ways** from the middle of the square to the lines, where they arrive straight. -/
def ways : Set (ℝ × ℝ) :=
  bend '' rays p

variable {p}

theorem mid_mem_ways : mid ∈ ways p :=
  ⟨mid, mem_insert _ _, bend_mid⟩

theorem size_le_of_mem_ways (hp : ∀ i, (p i).1 ∈ Ioo (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ ways p) :
    size q ≤ 1 := by
  obtain ⟨q, hq, rfl⟩ := hq
  exact size_bend_le_one_iff.2 (size_le_of_mem_rays hp hq)

/-- Points outside the square are fixed. -/
theorem size_bend_le_iff {q : ℝ × ℝ} {r : ℝ} (hr : 1 ≤ r) : size (bend q) ≤ r ↔ size q ≤ r := by
  by_cases h : size q ≤ 1
  · exact iff_of_true ((size_bend_le_one_iff.2 h).trans hr) (h.trans hr)
  · rw [bend_of_one_le (le_of_not_ge h)]

/-- The homeomorphism of space that bends every plane. -/
def bendSpace : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
  bend.prodCongr (.refl ℝ)

theorem bendSpace_mem_collar {ε : ℝ} (hε : 0 ≤ ε) {x : (ℝ × ℝ) × ℝ} :
    bendSpace x ∈ collar ε ↔ x ∈ collar ε :=
  and_congr_left' (size_bend_le_iff (by linarith))

theorem one_le_size_of_mem_lines {q : ℝ × ℝ} (hq : q ∈ lines p) : 1 ≤ size q := by
  obtain ⟨i, -, h⟩ := hq
  by_contra! h'
  obtain ⟨-, h''⟩ := size_le_iff.1 (le_refl (size q))
  rw [abs_le] at h''
  split_ifs at h <;> linarith

theorem bend_mem_lines {q : ℝ × ℝ} : bend q ∈ lines p ↔ q ∈ lines p := by
  constructor
  · intro h
    have h' := bend.injective (bend_of_one_le (one_le_size_of_mem_lines h))
    rwa [h'] at h
  · intro h
    rwa [bend_of_one_le (one_le_size_of_mem_lines h)]

theorem bendSpace_mem_figure {x : (ℝ × ℝ) × ℝ} : bendSpace x ∈ figure p ↔ x ∈ figure p :=
  and_congr_left' (or_congr size_bend_le_one_iff bend_mem_lines)

variable [Fintype ι] (p)

/-- **The push along the ways**: points off the ways and the lines are pushed off the square and
the lines. -/
def bentSlide (ε t : ℝ) (x : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  bendSpace (slide p ε t (bendSpace.symm x))

variable {p} {ε t : ℝ} {x : (ℝ × ℝ) × ℝ}

theorem bentSlide_zero : bentSlide p ε 0 x = x := by
  rw [bentSlide, slide_zero, Homeomorph.apply_symm_apply]

theorem bentSlide_of_notMem (hε : ε ∈ Icc (0 : ℝ) 1) (hp : ∀ i, (p i).1 ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∉ collar ε) : bentSlide p ε t x = x := by
  obtain ⟨x, rfl⟩ := bendSpace.surjective x
  rw [bentSlide, Homeomorph.symm_apply_apply,
    slide_of_notMem hε hp ht (mt (bendSpace_mem_collar hε.1).2 hx)]

theorem bentSlide_mem (hε : ε ∈ Icc (0 : ℝ) 1) (hp : ∀ i, (p i).1 ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ collar ε) : bentSlide p ε t x ∈ collar ε := by
  obtain ⟨x, rfl⟩ := bendSpace.surjective x
  rw [bentSlide, Homeomorph.symm_apply_apply, bendSpace_mem_collar hε.1]
  exact slide_mem hε hp ht ((bendSpace_mem_collar hε.1).1 hx)

theorem bentSlide_notMem (hε : ε ∈ Icc (0 : ℝ) 1) (hp : ∀ i, (p i).1 ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∉ figure p) : bentSlide p ε t x ∉ figure p := by
  obtain ⟨x, rfl⟩ := bendSpace.surjective x
  rw [bentSlide, Homeomorph.symm_apply_apply, bendSpace_mem_figure]
  exact slide_notMem hε hp ht (mt bendSpace_mem_figure.2 hx)

theorem bentSlide_one_notMem (hε : ε ∈ Ioc (0 : ℝ) 1) (hp : ∀ i, (p i).1 ∈ Ioo (0 : ℝ) 1)
    (hx : x ∉ (ways p ∪ lines p) ×ˢ {0}) : bentSlide p ε 1 x ∉ figure p := by
  obtain ⟨x, rfl⟩ := bendSpace.surjective x
  rw [bentSlide, Homeomorph.symm_apply_apply, bendSpace_mem_figure]
  exact slide_one_notMem hε hp fun h => hx ⟨h.1.imp (mem_image_of_mem bend) bend_mem_lines.2, h.2⟩

theorem continuousAt_bentSlide (hε : 0 ≤ ε) (hp : ∀ i, (p i).1 ∈ Ioo (0 : ℝ) 1) (t : ℝ)
    (hx : x ≠ (mid, 0)) :
    ContinuousAt (fun y : ℝ × (ℝ × ℝ) × ℝ => bentSlide p ε y.1 y.2) (t, x) := by
  have hx' : bendSpace.symm x ≠ (mid, 0) := fun h => hx <| by
    rw [← bendSpace.apply_symm_apply x, h]
    exact Prod.ext bend_mid rfl
  have h : ContinuousAt (fun y : ℝ × (ℝ × ℝ) × ℝ => (y.1, bendSpace.symm y.2)) (t, x) := by
    have := bendSpace.symm.continuous
    fun_prop
  exact bendSpace.continuous.continuousAt.comp
    (ContinuousAt.comp (f := fun y : ℝ × (ℝ × ℝ) × ℝ => (y.1, bendSpace.symm y.2)) (x := (t, x))
      (continuousAt_slide hε hp t hx') h)

end Push

end FurtherTheorems.GraphHQFT.Slide
