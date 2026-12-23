/-
The parts of the strand after a slide.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.SlideTube

/-!
# The parts of the strand after a slide

After a slide the strand consists of a cap and a cup, which lie in a box, of the strand before the
slide, and of a parallel of the circle over which it slides.  It runs through the parallel against
the direction of the circle.

## Main results

* `FurtherNotions.KirbySlide.slideLoop_cases`: outside the box the strand after the slide is one of the
  other two curves.
* `FurtherNotions.KirbySlide.slideStrand_cases`, `FurtherNotions.KirbySlide.parallel_cases`: outside the box
  the other two curves are the strand after the slide.
-/

open Set Filter Topology RibbonGraphB

noncomputable section

namespace FurtherNotions.KirbySlide

/-- The box that contains the cap and the cup. -/
def capBox : Set ℂ :=
  {z | |z.re| ≤ 1 / 2 ∧ |z.im| ≤ 11 / 40}

/-- The points `(s, x)` of the tube with `|s| ≤ 1 / 8` and `x` between `1 / 2` and `1` lie in the
box that contains the cap and the cup. -/
theorem slideTube_mem_capBox {s x : ℝ} (hs : |s| ≤ 1 / 8) (hx : x ∈ Icc (1 / 2 : ℝ) 1) :
    slideTube (s, x) ∈ capBox := by
  rw [slideTube_of_abs_le (by linarith) (by linarith [hx.1]) (by linarith [hx.2])]
  obtain ⟨h2, h3⟩ := abs_le.1 hs
  constructor <;> simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, add_zero,
    mul_one, zero_add]
  · exact abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Between the cap and the cup the strand runs along a parallel of the circle. -/
theorem slideLoop_parallel {σ : ℝ} (h : σ ∈ Icc (1 / 12 : ℝ) (11 / 12)) :
    slideLoop (4 * σ / 7) = slideTube (-σ, 1 / 2) := by
  rw [slideLoop_arc ⟨by linarith [h.1], by linarith [h.2]⟩, slideArc]
  congr 1
  split_ifs with h1
  · rw [arcHeight_of_ge (by linarith [h.1]), smoothStep_of_ge (by norm_num) (by linarith [h.1])]
    exact Prod.ext (by ring) (by norm_num)
  · rw [arcHeight_of_ge (by linarith [h.2]), smoothStep_of_ge (by norm_num) (by linarith [h.2])]
    exact Prod.ext (by ring) (by norm_num)

/-- The cap and the cup lie in the box. -/
theorem slideLoop_mem_capBox {σ : ℝ} (h : σ ∈ Icc (0 : ℝ) 1)
    (h' : σ ∉ Ioo (1 / 12 : ℝ) (11 / 12)) : slideLoop (4 * σ / 7) ∈ capBox := by
  have key : ∀ τ ∈ Icc (0 : ℝ) 1, |-1 / 8 + arcHeight τ / 8| ≤ 1 / 8 ∧
      1 - smoothStep (1 / 3) (2 / 3) τ / 2 ∈ Icc (1 / 2 : ℝ) 1 := fun τ hτ => by
    have h1 := arcHeight_nonneg hτ
    have h2 := arcHeight_le_half τ
    have h3 := smoothStep_nonneg (1 / 3) (2 / 3) τ
    have h4 := smoothStep_le_one (1 / 3) (2 / 3) τ
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rw [slideLoop_arc h, slideArc]
  split_ifs with h1
  · obtain ⟨h2, h3⟩ := key (8 * σ) ⟨by linarith [h.1], not_lt.1 fun h3 =>
      h' ⟨by linarith, by linarith⟩⟩
    exact slideTube_mem_capBox h2 h3
  · obtain ⟨h2, h3⟩ := key (8 * (1 - σ)) ⟨by linarith [h.2], not_lt.1 fun h3 =>
      h' ⟨by linarith, by linarith⟩⟩
    rw [← abs_neg] at h2
    rw [← slideTube_add_one]
    convert slideTube_mem_capBox h2 h3 using 3
    ring

/-- **The strand after a slide**: outside the box it runs along a parallel of the circle, against
its direction, or along the strand before the slide. -/
theorem slideLoop_cases (s : ℝ) : slideLoop s ∈ capBox ∨
    (∃ b, ∀ᶠ t in 𝓝 s, slideLoop t = slideTube (-(7 / 4 * t + b), 1 / 2)) ∨
    ∃ b, ∀ᶠ t in 𝓝 s, slideLoop t = slideStrand (7 / 4 * t + b) := by
  have hper : ∀ t, slideLoop (t - ⌊s⌋) = slideLoop t := fun t => by
    have h : Function.Periodic slideLoop 1 := slideLoop_add_one
    simpa using h.sub_int_mul_eq ⌊s⌋ (x := t)
  have hx : ∀ t, slideLoop t = slideLoop (4 * (7 / 4 * (t - ⌊s⌋)) / 7) := fun t => by
    rw [← hper]
    ring_nf
  have hev : Tendsto (fun t : ℝ => 7 / 4 * (t - ⌊s⌋)) (𝓝 s) (𝓝 (7 / 4 * (s - ⌊s⌋))) :=
    Continuous.tendsto (by fun_prop) s
  have h0 := Int.floor_le s
  have h1 := Int.lt_floor_add_one s
  rcases le_or_gt (7 / 4 * (s - ⌊s⌋)) 1 with h2 | h2
  · by_cases h3 : 7 / 4 * (s - ⌊s⌋) ∈ Ioo (1 / 12 : ℝ) (11 / 12)
    · refine .inr (.inl ⟨-(7 / 4 * ⌊s⌋), ?_⟩)
      filter_upwards [hev.eventually (Ioo_mem_nhds h3.1 h3.2)] with t ht
      rw [hx, slideLoop_parallel (Ioo_subset_Icc_self ht)]
      ring_nf
    · rw [hx]
      exact .inl (slideLoop_mem_capBox ⟨by linarith, h2⟩ h3)
  · refine .inr (.inr ⟨-(7 / 4 * ⌊s⌋) - 7 / 8, ?_⟩)
    filter_upwards [hev.eventually (Ioo_mem_nhds h2 (show _ < (7 / 4 : ℝ) by linarith))] with t ht
    rw [hx, slideLoop_strand (Ioo_subset_Icc_self ht)]
    ring_nf

/-- A closed curve that agrees with the strand after a slide outside the box. -/
theorem mem_capBox_or_eq_slideLoop {c : ℝ → ℂ} (hc : Function.Periodic c 1)
    (h0 : ∀ s, |s| ≤ 1 / 8 → c s ∈ capBox) {a : ℝ}
    (h1 : ∀ s ∈ Ioo (1 / 8 : ℝ) (7 / 8), c s = slideLoop (4 / 7 * s + a)) (s : ℝ) :
    c s ∈ capBox ∨ ∃ b, ∀ᶠ t in 𝓝 s, c t = slideLoop (4 / 7 * t + b) := by
  have hper : ∀ (t : ℝ) (k : ℤ), c (t - k) = c t := fun t k => by
    simpa using hc.sub_int_mul_eq k (x := t)
  have h2 := Int.floor_le s
  have h3 := Int.lt_floor_add_one s
  rcases le_or_gt (s - ⌊s⌋) (1 / 8) with h4 | h4
  · rw [← hper s ⌊s⌋]
    exact .inl (h0 _ (abs_le.2 ⟨by linarith, h4⟩))
  rcases le_or_gt (7 / 8) (s - ⌊s⌋) with h5 | h5
  · rw [← hper s (⌊s⌋ + 1)]
    exact .inl (h0 _ (abs_le.2 (by push_cast; constructor <;> linarith)))
  have hev : Tendsto (fun t : ℝ => t - ⌊s⌋) (𝓝 s) (𝓝 (s - ⌊s⌋)) :=
    Continuous.tendsto (by fun_prop) s
  refine .inr ⟨a - 4 / 7 * ⌊s⌋, ?_⟩
  filter_upwards [hev.eventually (Ioo_mem_nhds h4 h5)] with t ht
  rw [← hper t ⌊s⌋, h1 _ ht]
  ring_nf

/-- Outside the box the strand before a slide is part of the strand after the slide. -/
theorem slideStrand_cases (s : ℝ) : slideStrand s ∈ capBox ∨
    ∃ b, ∀ᶠ t in 𝓝 s, slideStrand t = slideLoop (4 / 7 * t + b) := by
  refine mem_capBox_or_eq_slideLoop slideStrand_add_one (fun s hs => ?_) (a := 1 / 2)
    (fun s hs => ?_) s
  · rw [← slideTube_one (by linarith)]
    exact slideTube_mem_capBox hs ⟨by norm_num, le_rfl⟩
  · rw [show 4 / 7 * s + 1 / 2 = 4 * (s + 7 / 8) / 7 by ring,
      slideLoop_strand ⟨by linarith [hs.1], by linarith [hs.2]⟩, add_sub_cancel_right]

/-- Outside the box the parallel of the circle is part of the strand after the slide. -/
theorem parallel_cases (s : ℝ) : slideTube (-s, 1 / 2) ∈ capBox ∨
    ∃ b, ∀ᶠ t in 𝓝 s, slideTube (-t, 1 / 2) = slideLoop (4 / 7 * t + b) := by
  refine mem_capBox_or_eq_slideLoop (c := fun s => slideTube (-s, 1 / 2)) (fun s => ?_)
    (fun s hs => ?_) (a := 0) (fun s hs => ?_) s
  · simp only
    rw [neg_add, ← slideTube_add_one, neg_add_cancel_right]
  · exact slideTube_mem_capBox (by rwa [abs_neg]) ⟨le_rfl, by norm_num⟩
  · rw [add_zero, show 4 / 7 * s = 4 * s / 7 by ring,
      slideLoop_parallel ⟨by linarith [hs.1], by linarith [hs.2]⟩]

end FurtherNotions.KirbySlide

end
