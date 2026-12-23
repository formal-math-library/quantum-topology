/-
A half plane opened along a slit.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Opening a slit of the half plane

The half plane of the points `(x, r)` with `0 ≤ r` is mapped onto itself so that the segment
`[-1, 1]` of its edge is folded onto the slit from `(0, 0)` to `(0, 1)`; nothing else is
identified, and far away nothing moves.

## Main definitions

* `HalfTwist.slit`: the map.

## Main results

* `HalfTwist.eq_or_of_slit_eq`: only opposite points of the segment are identified.
* `HalfTwist.exists_slit_eq`: the map is onto.
-/

open Set

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

/-- The displacement on the edge. -/
def edgeShift (y : ℝ) : ℝ := max 0 (min 1 (min (2 + y) (1 - y / 2)))

/-- The displacement at the depth `q`. -/
def slide (q y : ℝ) : ℝ := y + max 0 (1 - q) * edgeShift y

theorem continuous_slide : Continuous fun p : ℝ × ℝ => slide p.1 p.2 := by
  unfold slide edgeShift
  fun_prop

theorem edgeShift_eq_one {y : ℝ} (h : -1 ≤ y) (h' : y ≤ 0) : edgeShift y = 1 := by
  rw [edgeShift, min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]

theorem edgeShift_eq_zero {y : ℝ} (h : 2 ≤ |y|) : edgeShift y = 0 := by
  refine max_eq_left ((min_le_right _ _).trans ?_)
  rcases le_abs'.1 h with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem edgeShift_nonneg (y : ℝ) : 0 ≤ edgeShift y := le_max_left _ _

/-- The displacement falls slowly. -/
theorem edgeShift_le {y y' : ℝ} (h : y ≤ y') : edgeShift y ≤ edgeShift y' + (y' - y) / 2 := by
  have h1 : edgeShift y' + (y' - y) / 2 = max (0 + (y' - y) / 2)
      (min (1 + (y' - y) / 2) (min (2 + y' + (y' - y) / 2) (1 - y' / 2 + (y' - y) / 2))) := by
    simp only [edgeShift, max_add_add_right, min_add_add_right]
  rw [h1, edgeShift]
  exact max_le_max (by linarith) (min_le_min (by linarith) (min_le_min (by linarith) (by linarith)))

/-- At every depth the order is kept. -/
theorem strictMono_slide {q : ℝ} (hq : 0 ≤ q) : StrictMono (slide q) := fun y y' h => by
  have h1 := edgeShift_le h.le
  have h2 : max 0 (1 - q) ≤ 1 := max_le zero_le_one (by linarith)
  have h3 : 0 ≤ max 0 (1 - q) := le_max_left _ _
  have h4 : max 0 (1 - q) * (edgeShift y - edgeShift y') ≤ (y' - y) / 2 := by
    rcases le_total (edgeShift y - edgeShift y') 0 with h5 | h5
    · exact (mul_nonpos_of_nonneg_of_nonpos h3 h5).trans (by linarith)
    · nlinarith
  rw [slide, slide]
  nlinarith

theorem slide_eq_self {q y : ℝ} (h : 1 ≤ q ∨ 2 ≤ |y|) : slide q y = y := by
  rcases h with h | h
  · rw [slide, max_eq_left (by linarith), zero_mul, add_zero]
  · rw [slide, edgeShift_eq_zero h, mul_zero, add_zero]

/-- At every depth every place is reached. -/
theorem surjective_slide (q : ℝ) : Function.Surjective (slide q) := fun y => by
  have hc : Continuous (slide q) := continuous_slide.comp (by fun_prop : Continuous fun y => (q, y))
  have h1 : slide q (-(|y| + 2)) ≤ y := by
    rw [slide_eq_self (Or.inr (by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      linarith [abs_nonneg y]))]
    linarith [neg_abs_le y]
  have h2 : y ≤ slide q (|y| + 2) := by
    rw [slide_eq_self (Or.inr (by rw [abs_of_nonneg (by positivity)]; linarith [abs_nonneg y]))]
    linarith [le_abs_self y]
  exact mem_range_of_exists_le_of_exists_ge hc ⟨_, h1⟩ ⟨_, h2⟩

/-- The map that opens the slit, on the points `(x, r)`; below the edge it is constant along the
second coordinate. -/
def slit (p : ℝ × ℝ) : ℝ × ℝ :=
  let q := min (max p.2 0) |p.1|
  let y := slide q (max p.2 0 - |p.1|)
  (if 0 ≤ p.1 then q + max (-y) 0 else -(q + max (-y) 0), q + max y 0)

theorem min_add_max (q y : ℝ) : min (q + max y 0) (q + max (-y) 0) = q := by
  rcases le_total y 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith), add_zero, min_eq_left (by linarith)]
  · rw [max_eq_left h, max_eq_right (by linarith), add_zero, min_eq_right (by linarith)]

theorem max_sub_max (y : ℝ) : max y 0 - max (-y) 0 = y := by
  rcases le_total y 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring

/-- The two coordinates of the image, in terms of the depth and the place. -/
theorem abs_fst_slit {p : ℝ × ℝ} : |(slit p).1| = min (max p.2 0) |p.1| +
    max (-slide (min (max p.2 0) |p.1|) (max p.2 0 - |p.1|)) 0 := by
  have h : 0 ≤ min (max p.2 0) |p.1| +
      max (-slide (min (max p.2 0) |p.1|) (max p.2 0 - |p.1|)) 0 :=
    add_nonneg (le_min (le_max_right _ _) (abs_nonneg _)) (le_max_right _ _)
  rw [slit]
  split_ifs
  · exact abs_of_nonneg h
  · rw [abs_neg, abs_of_nonneg h]

/-- The map keeps the half plane. -/
theorem snd_slit_nonneg (p : ℝ × ℝ) : 0 ≤ (slit p).2 :=
  add_nonneg (le_min (le_max_right _ _) (abs_nonneg _)) (le_max_right _ _)

theorem min_slit (p : ℝ × ℝ) : min (slit p).2 |(slit p).1| = min (max p.2 0) |p.1| := by
  rw [abs_fst_slit]
  exact min_add_max _ _

theorem sub_slit (p : ℝ × ℝ) : (slit p).2 - |(slit p).1| =
    slide (min (max p.2 0) |p.1|) (max p.2 0 - |p.1|) := by
  rw [abs_fst_slit, slit]
  simp only [add_sub_add_left_eq_sub]
  exact max_sub_max _

/-- The map is continuous. -/
theorem continuous_slit : Continuous slit := by
  have h1 : Continuous fun p : ℝ × ℝ => slide (min (max p.2 0) |p.1|) (max p.2 0 - |p.1|) :=
    continuous_slide.comp (f := fun p : ℝ × ℝ => (min (max p.2 0) |p.1|, max p.2 0 - |p.1|))
      (by fun_prop)
  have h2 : Continuous fun p : ℝ × ℝ => min (max p.2 0) |p.1| +
      max (-slide (min (max p.2 0) |p.1|) (max p.2 0 - |p.1|)) 0 := by fun_prop
  have h3 : Continuous fun p : ℝ × ℝ => min (max p.2 0) |p.1| +
      max (slide (min (max p.2 0) |p.1|) (max p.2 0 - |p.1|)) 0 := by fun_prop
  refine Continuous.prodMk (h2.if_le h2.neg continuous_const continuous_fst fun p hp => ?_) h3
  have h4 : 0 ≤ slide 0 (max p.2 0) :=
    add_nonneg (le_max_right _ _) (mul_nonneg (le_max_left _ _) (edgeShift_nonneg _))
  rw [← hp, abs_zero, min_eq_right (le_max_right _ _), sub_zero, max_eq_right (by linarith),
    add_zero, neg_zero]

/-- The segment of the edge is folded onto the slit. -/
theorem slit_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : slit (x, 0) = (0, 1 - |x|) := by
  have h1 : slide 0 (-|x|) = 1 - |x| := by
    rw [slide, edgeShift_eq_one (by linarith) (by linarith [abs_nonneg x]), sub_zero,
      max_eq_right zero_le_one]
    ring
  have h2 : min (0 : ℝ) |x| = 0 := min_eq_left (abs_nonneg x)
  rw [slit]
  simp only [max_self, h2, zero_sub, h1]
  rw [max_eq_right (by linarith), max_eq_left (by linarith)]
  simp

/-- Far away nothing moves. -/
theorem slit_eq_self {p : ℝ × ℝ} (hp : 0 ≤ p.2) (h : 3 ≤ p.2 ∨ 3 ≤ |p.1|) : slit p = p := by
  have h1 : slide (min p.2 |p.1|) (p.2 - |p.1|) = p.2 - |p.1| := by
    refine slide_eq_self ?_
    by_contra! h0
    obtain ⟨h2, h3⟩ := h0
    obtain ⟨h4, h5⟩ := abs_lt.1 h3
    rcases min_lt_iff.1 h2 with h6 | h6 <;> rcases h with h | h <;> linarith
  have h2 : min p.2 |p.1| + max (-(p.2 - |p.1|)) 0 = |p.1| := by
    rcases le_total p.2 |p.1| with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
      ring
    · rw [min_eq_right h, max_eq_right (by linarith), add_zero]
  have h3 : min p.2 |p.1| + max (p.2 - |p.1|) 0 = p.2 := by
    rcases le_total p.2 |p.1| with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), add_zero]
    · rw [min_eq_right h, max_eq_left (by linarith)]
      ring
  rw [slit]
  simp only [max_eq_left hp, h1, h2, h3]
  refine Prod.ext ?_ rfl
  dsimp only
  split_ifs with h4
  · exact abs_of_nonneg h4
  · rw [abs_of_neg (not_le.1 h4), neg_neg]

/-- The image is on the edge exactly for the points of the edge off the segment. -/
theorem snd_slit_eq_zero_iff {p : ℝ × ℝ} (hp : 0 ≤ p.2) : (slit p).2 = 0 ↔ p.2 = 0 ∧ 1 ≤ |p.1| := by
  have hX := abs_nonneg p.1
  have h1 : (slit p).2 = min p.2 |p.1| + max (slide (min p.2 |p.1|) (p.2 - |p.1|)) 0 := by
    rw [slit, max_eq_left hp]
  rw [h1]
  constructor
  · intro h
    have h2 : 0 ≤ min p.2 |p.1| := le_min hp hX
    have h3 := le_max_right (slide (min p.2 |p.1|) (p.2 - |p.1|)) 0
    have h4 : min p.2 |p.1| = 0 := by linarith
    have h5 : slide (min p.2 |p.1|) (p.2 - |p.1|) ≤ 0 := (le_max_left _ 0).trans (by linarith)
    rw [h4, slide, sub_zero, max_eq_right zero_le_one, one_mul] at h5
    by_contra! h6
    have h7 : -1 < p.2 - |p.1| ∧ 0 ≤ p.2 := by
      refine ⟨?_, hp⟩
      rcases hp.eq_or_lt with h8 | h8
      · linarith [h6 h8.symm]
      · rcases min_choice p.2 |p.1| with h9 | h9 <;> linarith
    rcases le_total (p.2 - |p.1|) 0 with h8 | h8
    · rw [edgeShift_eq_one h7.1.le h8] at h5
      linarith
    · have h9 := edgeShift_le h8
      rw [edgeShift_eq_one (by norm_num) le_rfl] at h9
      linarith
  · rintro ⟨h0, h⟩
    have h2 : edgeShift (-|p.1|) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [h0, min_eq_left hX, slide, sub_zero, max_eq_right zero_le_one, zero_sub,
      max_eq_right (by linarith), add_zero]

/-- Depth and place determine the point up to the side. -/
theorem eq_of_min_eq {r r' x x' : ℝ} (h : min r x = min r' x') (h' : r - x = r' - x') :
    r = r' ∧ x = x' := by
  rcases le_total r x with h1 | h1
  · rw [min_eq_left h1, min_eq_left (by linarith)] at h
    exact ⟨h, by linarith⟩
  · rw [min_eq_right h1, min_eq_right (by linarith)] at h
    exact ⟨by linarith, h⟩

/-- **Only opposite points of the segment are identified.** -/
theorem eq_or_of_slit_eq {p p' : ℝ × ℝ} (hp : 0 ≤ p.2) (hp' : 0 ≤ p'.2) (h : slit p = slit p') :
    p = p' ∨ p.2 = 0 ∧ p'.2 = 0 ∧ p'.1 = -p.1 ∧ |p.1| ≤ 1 := by
  have h1 := min_slit p
  have h2 := sub_slit p
  rw [h, min_slit p', max_eq_left hp, max_eq_left hp'] at h1
  rw [h, sub_slit p', max_eq_left hp, max_eq_left hp', h1] at h2
  obtain ⟨h3, h4⟩ := eq_of_min_eq h1 ((strictMono_slide (le_min hp (abs_nonneg _))).injective h2)
  rcases abs_eq_abs.1 h4 with h5 | h5
  · exact Or.inl (Prod.ext h5.symm h3.symm)
  by_cases h0 : p.1 = 0
  · exact Or.inl (Prod.ext (by rw [h5, h0, neg_zero]) h3.symm)
  -- the two points are on different sides, so their image is on the slit
  have h6 : (slit p).1 = 0 := by
    have h7 := congrArg Prod.fst h
    simp only [slit, h3, h5, abs_neg] at h7 ⊢
    rcases lt_or_gt_of_ne h0 with h8 | h8
    · rw [if_neg (not_le.2 h8), if_pos (by linarith)] at h7
      rw [if_neg (not_le.2 h8)]
      linarith
    · rw [if_pos h8.le, if_neg (by linarith)] at h7
      rw [if_pos h8.le]
      linarith
  have h7 := min_slit p
  have h8 := sub_slit p
  rw [h6, abs_zero, min_eq_right (snd_slit_nonneg p), max_eq_left hp] at h7
  have h9 : p.2 = 0 := by
    rcases min_choice p.2 |p.1| with h | h
    · rw [← h, ← h7]
    · exact absurd (abs_eq_zero.1 (h.symm.trans h7.symm)) h0
  refine Or.inr ⟨h9, h3.trans h9, h5, ?_⟩
  by_contra! h10
  rw [h6, abs_zero, sub_zero, max_eq_left hp, ← h7, h9, zero_sub, slide, sub_zero,
    max_eq_right zero_le_one, one_mul] at h8
  have h11 := snd_slit_nonneg p
  have h12 : edgeShift (-|p.1|) < |p.1| := by
    rw [edgeShift, max_lt_iff]
    exact ⟨by linarith, (min_le_left _ _).trans_lt h10⟩
  linarith

/-- **The map is onto.** -/
theorem exists_slit_eq {p' : ℝ × ℝ} (hp' : 0 ≤ p'.2) : ∃ p : ℝ × ℝ, 0 ≤ p.2 ∧ slit p = p' := by
  set q := min p'.2 |p'.1| with hq
  have hq0 : 0 ≤ q := le_min hp' (abs_nonneg _)
  obtain ⟨y, hy⟩ := surjective_slide q (p'.2 - |p'.1|)
  have hmin := min_add_max q y
  have hsub : q + max y 0 - (q + max (-y) 0) = y := by
    rw [add_sub_add_left_eq_sub, max_sub_max]
  have hX : 0 ≤ q + max (-y) 0 := add_nonneg hq0 (le_max_right _ _)
  have hr : 0 ≤ q + max y 0 := add_nonneg hq0 (le_max_right _ _)
  have h1 : q + max (-(p'.2 - |p'.1|)) 0 = |p'.1| := by
    rcases le_total p'.2 |p'.1| with h | h
    · rw [hq, min_eq_left h, max_eq_left (by linarith)]
      ring
    · rw [hq, min_eq_right h, max_eq_right (by linarith), add_zero]
  have h2 : q + max (p'.2 - |p'.1|) 0 = p'.2 := by
    rcases le_total p'.2 |p'.1| with h | h
    · rw [hq, min_eq_left h, max_eq_right (by linarith), add_zero]
    · rw [hq, min_eq_right h, max_eq_left (by linarith)]
      ring
  rcases le_or_gt 0 p'.1 with h | h
  · refine ⟨(q + max (-y) 0, q + max y 0), hr, ?_⟩
    rw [slit]
    simp only [max_eq_left hr, abs_of_nonneg hX, hmin, hsub, hy, h1, h2, if_pos hX]
    exact Prod.ext (abs_of_nonneg h) rfl
  · refine ⟨(-(q + max (-y) 0), q + max y 0), hr, ?_⟩
    rw [slit]
    simp only [max_eq_left hr, abs_neg, abs_of_nonneg hX, hmin, hsub, hy, h1, h2]
    refine Prod.ext ?_ rfl
    dsimp only
    split_ifs with h3
    · -- only the edge of the slit has depth zero on this side
      have h4 : |p'.1| = 0 := by
        have h5 : q + max (-y) 0 = 0 := by linarith
        have h6 : q = 0 := by linarith [le_max_right (-y) 0]
        have h7 : 0 ≤ y := by linarith [le_max_left (-y) 0]
        have h8 : 0 ≤ slide q y :=
          add_nonneg h7 (mul_nonneg (le_max_left _ _) (edgeShift_nonneg _))
        rw [hy] at h8
        rw [← h1, h6, max_eq_right (by linarith), add_zero]
      exact absurd (abs_eq_zero.1 h4) h.ne
    · rw [abs_of_neg h, neg_neg]

end FurtherProofs.ContactClass.HalfTwist
