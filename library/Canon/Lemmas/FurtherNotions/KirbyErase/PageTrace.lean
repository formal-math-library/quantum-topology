/-
The framed link of the standard form in the chart along the page through a standing 1-handle.
-/
import Canon.Lemmas.FurtherNotions.KirbyErase.CapLoop
import Canon.Lemmas.FurtherNotions.KirbyErase.PageChart
import Canon.Lemmas.FurtherNotions.KirbyErase.PageCurves
import Canon.Lemmas.FurtherNotions.KirbyErase.Rest
import Canon.Lemmas.FurtherNotions.KirbySteps.PushLayers

/-!
# The standard form in the chart of the page

The framed link of a relative 2-handlebody in standard form is drawn in space.  Above the last
standing 1-handle let it consist of vertical strands and of the cap that joins the innermost legs.
We read it in the chart along the page through this handle, and we read in space what is left after
the strands have been moved to cups in the chart.

## Main results

* `FurtherNotions.KirbyErase.pageChart_mem_iff`: the framed link in the chart.
* `FurtherNotions.KirbyErase.trace_slid`: the framed link in space after the strands have become cups.
-/

open Set Function Metric Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyErase

open RelativeHandlebody

variable {s t m n a c a' c' : ℕ} {k : ℕ → ℕ} {ε : ℝ} {X : Set ℝ}
  {G : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}

/-- The page above the last of `m + 1` standing handles is free. -/
theorem isPage_standing {W : OneHandlebody s t} (hh : 9 ≤ W.height)
    (hV : W.handles = {φ | ∃ i < m + 1, φ = standardFoot (s + i) (1 / 2)}) :
    IsPage W.region (s + m) (1 / 2) (33 / 4) := by
  obtain ⟨h, _, H, _, _⟩ := W
  obtain rfl : H = standingFeet s (m + 1) := hV
  have hh : 9 ≤ h := hh
  have hh2 : 2 < h := by linarith
  show IsPage (standingBase s (m + 1) t hh2).region (s + m) (1 / 2) (33 / 4)
  refine ⟨by norm_num, Or.inl (Or.inr ⟨m, m.lt_succ_self, rfl⟩),
    fun b p h0 h1 h2 => isFreeAbove_standing hh2 b p h0 h1 (by linarith), fun p _ h1 h2 => ?_,
    fun p _ h1 h2 ψ hψ b v hv e => ?_⟩
  · show 0 < p 2 ∧ p 2 < h
    constructor <;> linarith
  · obtain ⟨e', rfl⟩ : ∃ e' : Stand s (m + 1) t, ψ = standardFoot e'.number (e'.level h) :=
      mem_feet_iff.1 hψ
    have h3 := abs_le.1 (abs_apply_le hv 2)
    have h4 := congrArg (fun p : Space => p 2) e
    simp only [standardFoot_apply_two] at h4
    obtain i | i | i := e' <;> simp only [Stand.level] at h4 <;> linarith

section Points

variable {i : ℕ} {η T y u : ℝ} {z : ℂ} {R : Region} {q : Space}

/-- The points of space that belong to a point of the chart. -/
theorem IsPage.exists_of_pageChart_eq (h : IsPage R i (1 / 2) T) (hη : 0 < η) {x₀ : R.Front}
    (hz : z ∈ nearDomain η ∪ farDomain η T) (hq : q ∈ R.outside)
    (e : pageChart R i (1 / 2) η x₀ (z, y) = R.point x₀ q) :
    (pageHeight η z < 3 / 2 ∧ |1 / 2 - pageDistance z| < 1 / 4 ∧ ∃ b, ∃ u ∈ Ioo (0 : ℝ) (3 / 4),
      q = legPoint i (1 / 2) b (1 / 2 - pageDistance z, y) u) ∨
    z ∈ farDomain η T ∧ q = flatPoint i (1 / 2) η (z, y) := by
  obtain hz | hz := hz
  · have hm := foldCoord_mem (p := (z, y)) hη hz
    refine Or.inl ⟨hz.1, hm.1, ?_⟩
    rw [pageChart_of_near hη x₀ hz] at e
    obtain ⟨b, hb⟩ := h.isCable.exists_eq_cableTurn hm
    have h1 := h.isCable.cableChart_cableTurn x₀ b hb
    rw [Region.cableTurn_cableTurn, e, eq_comm,
      Region.point_eq_point_iff (h.isCable.mem_outside b _ hb) hq, h.isCable.rel_iff b _ hb] at h1
    have key : ∀ (c : Bool) (t : ℝ), -1 < t → t < 3 / 2 →
        q = standardFoot i (1 / 2) c (cableRay 1 ((1 / 2 - pageDistance z, y), t)) →
        ∃ b, ∃ u ∈ Ioo (0 : ℝ) (3 / 4), q = legPoint i (1 / 2) b (1 / 2 - pageDistance z, y) u :=
      fun c t h2 h3 e => ⟨c, _, ⟨cableHeight_pos h2,
        (cableHeight_lt_iff (by norm_num)).2 (h3.trans_eq (by norm_num))⟩,
          e.trans (standardFoot_cableRay i _ c _)⟩
    have h2 : (Region.cableTurn b (foldCoord η (z, y))).1 = (1 / 2 - pageDistance z, y) := by
      cases b <;> rfl
    have h3 : Region.cableTurn b (foldCoord η (z, y)) =
      ((1 / 2 - pageDistance z, y), (Region.cableTurn b (foldCoord η (z, y))).2) := Prod.ext h2 rfl
    obtain h1 | ⟨h4, h1⟩ := h1
    · rw [h3] at h1
      exact key b _ hb.2.1 hb.2.2 h1
    · rw [h2] at h1
      exact key (!b) _ (by linarith) (by linarith [hb.2.1]) h1
  · rw [pageChart_of_far x₀ hz, eq_comm, Region.point_eq_point_iff hq
      (h.flatPoint_mem_outside hη hz), h.rel_flatPoint_iff hη hz] at e
    exact Or.inr ⟨hz, e⟩

/-- The points over the feet are in the image of the chart. -/
theorem IsPage.legPoint_mem_image (h : IsPage R i (1 / 2) T) (hη : 0 < η) (x₀ : R.Front) {b : Bool}
    {x : ℝ × ℝ} (hx : |x.1| < 1 / 4) (hu : u ∈ Ioo (0 : ℝ) (3 / 4))
    (hq : legPoint i (1 / 2) b x u ∈ R.outside) :
    R.point x₀ (legPoint i (1 / 2) b x u) ∈
      pageChart R i (1 / 2) η x₀ '' ((nearDomain η ∪ farDomain η T) ×ˢ univ) := by
  obtain ⟨t, rfl⟩ := exists_cableHeight_eq x hu.1
  have h1 : -1 < t := neg_one_lt_of_legPoint_mem_outside (q := (x, t)) h.mem_feet hq
  have h2 : t < 3 / 2 := ((cableHeight_lt_iff (by norm_num)).1 hu.2).trans_eq (by norm_num)
  have hx' := abs_lt.1 hx
  have h0 : 0 < 1 / 2 - x.1 := by linarith
  have hX : pageDistance (page η (1 / 2 - x.1) (Region.cableTurn b (x, t)).2) = 1 / 2 - x.1 := by
    rw [pageDistance_page, abs_of_pos h0]
  have hf : foldCoord η (page η (1 / 2 - x.1) (Region.cableTurn b (x, t)).2, x.2) =
      Region.cableTurn b (x, t) := by
    have h3 : (Region.cableTurn b (x, t)).1 = x := by cases b <;> rfl
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp only [foldCoord, hX, h3, sub_sub_cancel]
    · simp only [foldCoord, h3]
    · show (2 * η * (1 / 2 - x.1) * (Region.cableTurn b (x, t)).2) / (2 * η * pageDistance _) = _
      rw [hX]
      exact mul_div_cancel_left₀ _ (by positivity)
  have hz : page η (1 / 2 - x.1) (Region.cableTurn b (x, t)).2 ∈ nearDomain η := by
    refine ⟨?_, by rw [hX]; linarith, by rw [hX]; linarith⟩
    rw [pageHeight_page hη]
    have : |t| < 3 / 2 := abs_lt.2 ⟨by linarith, h2⟩
    cases b
    · exact this
    · exact (abs_neg t).trans_lt this
  refine ⟨(page η (1 / 2 - x.1) (Region.cableTurn b (x, t)).2, x.2), ⟨Or.inl hz, mem_univ _⟩, ?_⟩
  rw [pageChart_of_near hη x₀ hz, hf, h.isCable.cableChart_cableTurn x₀ b
    (q := (x, t)) ⟨hx, h1, h2⟩, standardFoot_cableRay]

/-- The points above the handle are in the image of the chart. -/
theorem IsPage.point_mem_image (hη : 0 < η) (x₀ : R.Front)
    (h0 : |q 0 - (2 * i + 1)| < 1) (h1 : 23 / 20 < q 2) (h2 : q 2 < T - 1 / 4) :
    R.point x₀ q ∈
      pageChart R i (1 / 2) η x₀ '' ((nearDomain η ∪ farDomain η T) ×ˢ univ) := by
  have hH : pageHeight η (page η (2 * i + 1 - q 0) (q 2 + 1 / 4)) = q 2 + 1 / 4 := by
    rw [pageHeight_page hη, abs_of_pos (by linarith)]
  have hz : page η (2 * i + 1 - q 0) (q 2 + 1 / 4) ∈ farDomain η T := by
    refine ⟨by rw [hH]; linarith, by rw [hH]; linarith, ?_⟩
    rw [abs_re hη, hH, pageDistance_page, abs_sub_comm]
    have : 0 < 2 * η * (q 2 + 1 / 4) := by
      have : 0 < q 2 + 1 / 4 := by linarith
      positivity
    nlinarith
  refine ⟨(page η (2 * i + 1 - q 0) (q 2 + 1 / 4), q 1), ⟨Or.inr hz, mem_univ _⟩, ?_⟩
  rw [pageChart_of_far x₀ hz]
  congr 1
  have : q 2 + 1 / 4 ≠ 0 := by linarith
  ext j
  fin_cases j
  · show 2 * i + 1 - (2 * η * (2 * i + 1 - q 0) * (q 2 + 1 / 4)) / (2 * η * pageHeight η _) = q 0
    rw [hH]
    field_simp
    ring
  · rfl
  · show 1 / 2 + pageHeight η _ - 3 / 4 = q 2
    rw [hH]
    ring

end Points

section Sets

variable {S : FramedTangleB a c} {i : ℕ} {x : ℝ × ℝ} {b : Bool} {u x₀ : ℝ} {q : Space}

/-- The points of the upright ribbon of half width `ε` over a plane set. -/
theorem mem_segments_upright {C : Set (ℝ × ℝ)} {p : ℝ × ℝ × ℝ} :
    p ∈ segments ε (upright C) ↔ |p.2.1| ≤ ε ∧ (p.1, p.2.2) ∈ C := by
  constructor
  · rintro ⟨_, ⟨⟨x, z⟩, h, rfl⟩, r, hr, rfl⟩
    simpa using ⟨hr, h⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, ⟨_, h2, rfl⟩, -p.2.1, by rwa [abs_neg], by simp⟩

/-- The standard form to the right of the handles and below the tangle `G`. -/
theorem mem_standard_iff {C : Set (ℝ × ℝ)} (hS : 7 ≤ S.height) (hG : S.framing = upright C ∪ G)
    (hG7 : ∀ q ∈ G, ∀ r, |r| ≤ ε → 7 ≤ (q.1 + r • q.2).2.2) (hq : 2 * (s + m : ℕ) ≤ q 0)
    (hq' : q 2 < 8) : q ∈ lowerLegs s m k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t (S.height + 2) ε ↔
      |q 1| ≤ ε ∧ (q 0, q 2 - 1) ∈ C := by
  have h1 : q ∉ lowerLegs s m k ε := fun h => (lt_of_mem_lowerLegs h).not_ge (by linarith)
  have h2 : (q 0, q 1, q 2 - 1) ∉ segments ε G := by
    rintro ⟨p, hp, r, hr, e⟩
    have := hG7 p hp r hr
    rw [← e] at this
    exact this.not_gt (show q 2 - 1 < 7 by linarith)
  have h3 : q ∉ upperLegs t (S.height + 2) ε := fun h => by linarith [h.1]
  rw [mem_union, mem_union, or_iff_right h1, or_iff_left h3, mem_image_raise_ribbon, hG,
    mem_segments_union, or_iff_left h2, mem_segments_upright]

/-- The distance from the middle of the handle of the points over its feet. -/
theorem abs_sub_eq (b : Bool) {v y : ℝ} (hy : |y| < 1 / 4) (hu : 0 < u)
    (h : v = (2 * i + b.toNat : ℕ) + 1 / 2 + (if b then -1 else 1) * (y * spread u)) :
    |v - (2 * i + 1)| = 1 / 2 - y * spread u := by
  have h1 := abs_lt.1 (abs_foot_mul_lt false hy hu)
  simp at h1
  rw [h]
  cases b
  · rw [abs_of_neg] <;> push_cast <;> simp <;> linarith
  · rw [abs_of_pos] <;> push_cast <;> simp <;> linarith

/-- The distance of a point over a foot from the middle of the handle. -/
theorem abs_legPoint_sub (hx : |x.1| < 1 / 4) (hu : 0 < u) :
    |legPoint i (1 / 2) b x u 0 - (2 * i + 1)| = 1 / 2 - x.1 * spread u :=
  abs_sub_eq b hx hu legPoint_apply_zero

/-- The points over the feet, by their distance from the middle of the handle. -/
theorem exists_legPoint_eq_of_abs {y : ℝ} (hu : 0 < q 2 - 1 / 2) (hy : |y| < 1 / 4)
    (h : |q 0 - (2 * i + 1)| = 1 / 2 - y * spread (q 2 - 1 / 2)) :
    ∃ (b : Bool) (x : ℝ × ℝ), |x.1| < 1 / 4 ∧ legPoint i (1 / 2) b x (q 2 - 1 / 2) = q := by
  have h1 := spread_pos hu
  have h2 : |y * spread (q 2 - 1 / 2)| < 1 / 4 * spread (q 2 - 1 / 2) := by
    rw [abs_mul, abs_of_pos h1]
    exact mul_lt_mul_of_pos_right hy h1
  obtain h3 | h3 := le_total (q 0) (2 * i + 1)
  · rw [abs_of_nonpos (by linarith)] at h
    refine ⟨false, exists_legPoint_eq hu (lt_of_eq_of_lt ?_ h2)⟩
    congr 1
    simp
    linarith
  · rw [abs_of_nonneg (by linarith)] at h
    refine ⟨true, exists_legPoint_eq hu (lt_of_eq_of_lt ?_ h2)⟩
    rw [← abs_neg]
    congr 1
    push_cast
    simp
    linarith

/-- The cups stand high above the middle of the handle. -/
theorem le_of_mem_cups {v w : ℝ} (h : (v, w) ∈ cups x₀ n) : 4 ≤ w ∧ |v - x₀| < 1 := by
  obtain ⟨-, j, hj, e⟩ := mem_cups_iff.1 h
  obtain ⟨h1, h2⟩ := half_mem hj.le
  have hf := flare_pos (w - (4 + (j + 1) / (n + 1)))
  have h3 : 0 ≤ half n j ^ 2 * (w - (4 + (j + 1) / (n + 1))) := e ▸ by positivity
  have h4 := nonneg_of_mul_nonneg_right h3 (pow_pos (by linarith) 2)
  have h5 : (0 : ℝ) ≤ (j + 1) / (n + 1) := by positivity
  refine ⟨by linarith, lt_of_le_of_lt (abs_le_of_sq_le_sq (le_of_mul_le_mul_right ?_ hf)
    (by linarith)) (by linarith : half n j < 1)⟩
  rw [e]
  exact mul_le_mul_of_nonneg_left (le_flare _) (sq_nonneg _)

/-- The points over the feet have an abscissa of at least `2 i`. -/
theorem le_legPoint_apply_zero (hx : |x.1| < 1 / 4) (hu : 0 < u) :
    2 * (i : ℝ) ≤ legPoint i (1 / 2) b x u 0 := by
  have h1 := abs_legPoint_sub (i := i) (b := b) hx hu
  have h2 := abs_lt.1 (abs_foot_mul_lt false hx hu)
  have h3 := neg_abs_le (legPoint i (1 / 2) b x u 0 - (2 * i + 1))
  simp at h2
  linarith

/-- The place of a leg on a foot, by the distance of the leg from the middle of the handle. -/
theorem offset_eq_iff {j : ℕ} {y : ℝ} : y = offset (n + 1) j ↔ 1 / 2 - y = half n j := by
  rw [half, sub_right_inj]

/-- Vertical strands over the feet of the last handle. -/
theorem legPoint_mem_strands_iff (hx : |x.1| < 1 / 4) (hu : u ∈ Ioo (0 : ℝ) (3 / 4)) :
    |legPoint i (1 / 2) b x u 1| ≤ ε ∧
        (legPoint i (1 / 2) b x u 0, legPoint i (1 / 2) b x u 2 - 1) ∈ strands (2 * i + 1) n ↔
      1 / 2 ≤ u ∧ |x.2| ≤ ε ∧ ∃ j < n, 1 / 2 - x.1 = half n j := by
  rw [legPoint_apply_two]
  by_cases h : 1 / 2 ≤ u
  · have h1 := spread_of_ge (z := u) (by linarith)
    have h2 := abs_legPoint_sub (i := i) (b := b) hx hu.1
    rw [h1, mul_one] at h2
    rw [legPoint_apply_one, h1, mul_one]
    refine ⟨fun h3 => ⟨h, h3.1, h2 ▸ h3.2.1⟩, fun h3 => ⟨h3.2.1, ?_, ?_⟩⟩
    · show ∃ j < n, |legPoint i (1 / 2) b x u 0 - (2 * i + 1)| = half n j
      rw [h2]
      exact h3.2.2
    · show 1 / 2 + u - 1 ∈ Icc (0 : ℝ) 7
      constructor <;> linarith [hu.2]
  · exact iff_of_false (fun h3 => h (by linarith [h3.2.2.1])) fun h3 => h h3.1

/-- The cap over the feet of the last handle. -/
theorem legPoint_mem_cap_iff (hx : |x.1| < 1 / 4) (hu : u ∈ Ioo (0 : ℝ) (3 / 4)) :
    |legPoint i (1 / 2) b x u 1| ≤ ε ∧
        (legPoint i (1 / 2) b x u 0, legPoint i (1 / 2) b x u 2 - 1) ∈ cap (2 * i + 1) n ↔
      1 / 2 ≤ u ∧ |x.2| ≤ ε ∧ 1 / 2 - x.1 = half n n := by
  rw [legPoint_apply_two, mem_cap_iff_of_le (by linarith [hu.2])]
  by_cases h : 1 / 2 ≤ u
  · have h1 := spread_of_ge (z := u) (by linarith)
    have h2 := abs_legPoint_sub (i := i) (b := b) hx hu.1
    rw [h1, mul_one] at h2
    rw [legPoint_apply_one, h1, mul_one, h2, and_iff_right h,
      and_iff_right (a := 0 ≤ 1 / 2 + u - 1) (by linarith)]
  · exact iff_of_false (fun h3 => h (by linarith [h3.2.1])) fun h3 => h h3.1

variable {S' : FramedTangleB a' c'} (hX : ∀ x ∈ X, x < 2 * (s + m : ℕ))
  (hG7 : ∀ q ∈ G, ∀ r, |r| ≤ ε → 7 ≤ (q.1 + r • q.2).2.2)

include hX hG7

/-- The standard form over the feet of the last handle. -/
theorem legPoint_mem_iff (hS : 7 ≤ S.height) (hk : k m = n + 1)
    (hG : S.framing = upright (lines X ∪ strands (2 * (s + m : ℕ) + 1) n ∪
      cap (2 * (s + m : ℕ) + 1) n) ∪ G) (hx : |x.1| < 1 / 4) (hu : u ∈ Ioo (0 : ℝ) (3 / 4)) :
    legPoint (s + m) (1 / 2) b x u ∈
        lowerLegs s (m + 1) k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t (S.height + 2) ε ↔
      |x.2| ≤ ε ∧ ((∃ j < n, 1 / 2 - x.1 = half n j) ∨ 1 / 2 - x.1 = half n n) := by
  have h0 := le_legPoint_apply_zero (i := s + m) (b := b) hx hu.1
  have h2 := legPoint_apply_two (i := s + m) (b := b) (x := x) (z := u)
  have hX' : (legPoint (s + m) (1 / 2) b x u 0, legPoint (s + m) (1 / 2) b x u 2 - 1) ∉ lines X :=
    fun h => (hX _ h.1).not_ge h0
  have e : legPoint (s + m) (1 / 2) b x u ∈
      lowerLegs s (m + 1) k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t (S.height + 2) ε ↔
      legPoint (s + m) (1 / 2) b x u ∈
        lowerLegs s m k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t (S.height + 2) ε ∨
      legPoint (s + m) (1 / 2) b x u 2 ≤ 1 ∧
        raise (-1 / 2) (legPoint (s + m) (1 / 2) b x u) ∈ legs (s + m) (k m) ε := by
    simp only [mem_union, mem_lowerLegs_add_one]
    tauto
  rw [e, mem_standard_iff hS hG hG7 h0 (by linarith [hu.2]), mem_union, mem_union,
    or_iff_right hX', and_or_left, legPoint_mem_strands_iff hx hu, legPoint_mem_cap_iff hx hu,
    legPoint_mem_legs_iff hx hu.1, hk, h2]
  have h3 : x ∈ legSection (n + 1) ε ↔
      |x.2| ≤ ε ∧ ((∃ j < n, 1 / 2 - x.1 = half n j) ∨ 1 / 2 - x.1 = half n n) := by
    simp only [legSection, mem_ofPred_eq, offset_eq_iff, Nat.exists_lt_succ_right]
  have h4 : 1 / 2 + u ≤ 1 ↔ u ≤ 1 / 2 := by constructor <;> intro <;> linarith
  rw [h3, h4, ← and_or_left, ← and_or_left, ← or_and_right, and_iff_right (le_total _ _)]

/-- After the slides only the loop runs over the feet of the last handle. -/
theorem legPoint_mem_slid_iff (hS : 7 ≤ S'.height)
    (hG : S'.framing = upright (lines X ∪ cups (2 * (s + m : ℕ) + 1) n) ∪ G) (hx : |x.1| < 1 / 4)
    (hu : u ∈ Ioo (0 : ℝ) (3 / 4)) :
    legPoint (s + m) (1 / 2) b x u ∈
        lowerLegs s m k ε ∪ raise 1 '' ribbon ε S' ∪ upperLegs t (S'.height + 2) ε ∪
          capLoop (s + m) n ε ↔ |x.2| ≤ ε ∧ 1 / 2 - x.1 = half n n := by
  have h0 := le_legPoint_apply_zero (i := s + m) (b := b) hx hu.1
  have h2 := legPoint_apply_two (i := s + m) (b := b) (x := x) (z := u)
  have hX' : (legPoint (s + m) (1 / 2) b x u 0, legPoint (s + m) (1 / 2) b x u 2 - 1) ∉ lines X :=
    fun h => (hX _ h.1).not_ge h0
  have hc : (legPoint (s + m) (1 / 2) b x u 0, legPoint (s + m) (1 / 2) b x u 2 - 1) ∉
      cups (2 * (s + m : ℕ) + 1) n := fun h => by
    obtain ⟨-, j, -, v, h4⟩ := h
    have h5 := congrArg Prod.snd h4
    have h6 : (0 : ℝ) ≤ (j + 1) / (n + 1) := by positivity
    simp only [arch, h2] at h5
    nlinarith [hu.2, sq_nonneg v]
  have hs := spread_pos hu.1
  have h3 : legPoint (s + m) (1 / 2) b x u ∈ capLoop (s + m) n ε ↔
      u ≤ 1 / 2 ∧ |x.2| ≤ ε ∧ 1 / 2 - x.1 = half n n ∨
        1 / 2 ≤ u ∧ |x.2| ≤ ε ∧ 1 / 2 - x.1 = half n n := by
    refine or_congr ?_ (legPoint_mem_cap_iff hx hu)
    have e : 1 / 2 + u - 1 / 2 = u := by ring
    rw [mem_ofPred_eq, h2, e, legPoint_apply_one, abs_legPoint_sub hx hu.1, abs_mul, abs_of_pos hs,
      mul_le_mul_iff_left₀ hs, sub_right_inj, mul_left_inj' hs.ne', offset_eq_iff]
    constructor
    · rintro ⟨-, h4, h5⟩
      exact ⟨by linarith, h5⟩
    · rintro ⟨h4, h5⟩
      exact ⟨by linarith [hu.1], by linarith, h5⟩
  rw [mem_union, mem_standard_iff hS hG hG7 h0 (by linarith [hu.2]), mem_union, or_iff_right hX',
    or_iff_right fun h => hc h.2, h3, ← or_and_right, and_iff_right (le_total _ _)]

/-- The standard form above the last handle. -/
theorem mem_iff_of_far (hS : 7 ≤ S.height)
    (hG : S.framing = upright (lines X ∪ strands (2 * (s + m : ℕ) + 1) n ∪
      cap (2 * (s + m : ℕ) + 1) n) ∪ G) (h0 : |q 0 - (2 * (s + m : ℕ) + 1)| < 1) (h1 : 1 < q 2)
    (h2 : q 2 < 8) :
    q ∈ lowerLegs s (m + 1) k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t (S.height + 2) ε ↔
      |q 1| ≤ ε ∧ ((∃ j < n, |q 0 - (2 * (s + m : ℕ) + 1)| = half n j) ∨
        (q 0, q 2 - 1) ∈ cap (2 * (s + m : ℕ) + 1) n) := by
  have h3 := abs_lt.1 h0
  have h4 : 2 * (s + m : ℕ) ≤ q 0 := by linarith
  have e : q ∈ lowerLegs s (m + 1) k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t (S.height + 2) ε ↔
      q ∈ lowerLegs s m k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t (S.height + 2) ε := by
    simp only [mem_union, mem_lowerLegs_add_one]
    have := h1.not_ge
    tauto
  have hX' : (q 0, q 2 - 1) ∉ lines X := fun h => (hX _ h.1).not_ge h4
  have h5 : (q 0, q 2 - 1) ∈ strands (2 * (s + m : ℕ) + 1) n ↔
      ∃ j < n, |q 0 - (2 * (s + m : ℕ) + 1)| = half n j :=
    and_iff_left ⟨by linarith, by linarith⟩
  rw [e, mem_standard_iff hS hG hG7 h4 h2, mem_union, mem_union, or_iff_right hX', h5]

/-- The cups and the loop above the last handle. -/
theorem mem_slid_iff_of_far (hS : 7 ≤ S'.height)
    (hG : S'.framing = upright (lines X ∪ cups (2 * (s + m : ℕ) + 1) n) ∪ G)
    (h0 : |q 0 - (2 * (s + m : ℕ) + 1)| < 1) (h1 : 1 < q 2) (h2 : q 2 < 8) :
    q ∈ lowerLegs s m k ε ∪ raise 1 '' ribbon ε S' ∪ upperLegs t (S'.height + 2) ε ∪
        capLoop (s + m) n ε ↔
      |q 1| ≤ ε ∧ ((q 0, q 2 - 1) ∈ cups (2 * (s + m : ℕ) + 1) n ∨
        (q 0, q 2 - 1) ∈ cap (2 * (s + m : ℕ) + 1) n) := by
  have h3 := abs_lt.1 h0
  have h4 : 2 * (s + m : ℕ) ≤ q 0 := by linarith
  have hX' : (q 0, q 2 - 1) ∉ lines X := fun h => (hX _ h.1).not_ge h4
  have h5 : q ∈ capLoop (s + m) n ε ↔ |q 1| ≤ ε ∧ (q 0, q 2 - 1) ∈ cap (2 * (s + m : ℕ) + 1) n :=
    or_iff_right fun h => h.2.1.not_gt h1
  rw [mem_union, mem_standard_iff hS hG hG7 h4 h2, mem_union, or_iff_right hX', h5, ← and_or_left]

omit hX hG7 in
/-- Off the chart the slides change nothing. -/
theorem mem_iff_mem_slid (hS : S'.height = S.height)
    (hG : S.framing = upright (lines X ∪ strands (2 * (s + m : ℕ) + 1) n ∪
      cap (2 * (s + m : ℕ) + 1) n) ∪ G)
    (hG' : S'.framing = upright (lines X ∪ cups (2 * (s + m : ℕ) + 1) n) ∪ G)
    (h : ∀ b (x : ℝ × ℝ), |x.1| < 1 / 4 → ∀ u ∈ Ioo (0 : ℝ) (3 / 4),
      legPoint (s + m) (1 / 2) b x u ≠ q)
    (h' : |q 0 - (2 * (s + m : ℕ) + 1)| < 1 → 23 / 20 < q 2 → 8 ≤ q 2) :
    q ∈ lowerLegs s (m + 1) k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t (S.height + 2) ε ↔
      q ∈ lowerLegs s m k ε ∪ raise 1 '' ribbon ε S' ∪ upperLegs t (S'.height + 2) ε ∪
          capLoop (s + m) n ε := by
  -- the point does not lie over a foot
  have h1 : ∀ y : ℝ, |y| < 1 / 4 → 0 < q 2 - 1 / 2 → q 2 - 1 / 2 < 3 / 4 →
      |q 0 - (2 * (s + m : ℕ) + 1)| ≠ 1 / 2 - y * spread (q 2 - 1 / 2) := fun y hy h2 h3 e => by
    obtain ⟨b, x, hx, e'⟩ := exists_legPoint_eq_of_abs h2 hy e
    exact h b x hx _ ⟨h2, h3⟩ e'
  have h2 : ¬(q 2 ≤ 1 ∧ raise (-1 / 2) q ∈ legs (s + m) (k m) ε) := by
    rintro ⟨h3, h4⟩
    obtain ⟨j, b, h5, -, h6⟩ := mem_legs_iff.1 h4
    have e : raise (-1 / 2) q 2 = q 2 - 1 / 2 := by
      rw [raise_apply_two]
      ring
    rw [e] at h5 h6
    rw [raise_apply_zero] at h6
    have h7 : |offset (k m) j| < 1 / 4 := (abs_offset_lt j.2).trans (by norm_num)
    exact h1 _ h7 h5 (by linarith) (abs_sub_eq b h7 h5 h6)
  have h3 : ∀ j ≤ n, |q 0 - (2 * (s + m : ℕ) + 1)| = half n j → 1 ≤ q 2 → 8 ≤ q 2 :=
    fun j hj e h3 => by
      have h4 := half_mem hj
      refine h' (e ▸ by linarith [h4.2]) (not_le.1 fun h5 => ?_)
      refine h1 (offset (n + 1) j) ((abs_offset_lt (Nat.lt_succ_of_le hj)).trans (by norm_num))
        (by linarith) (by linarith) ?_
      rw [e, half, spread_of_ge (by linarith), mul_one]
  have h4 : (q 0, q 2 - 1) ∈ strands (2 * (s + m : ℕ) + 1) n ↔
      (q 0, q 2 - 1) ∈ cups (2 * (s + m : ℕ) + 1) n := by
    constructor
    · rintro ⟨⟨j, hj, e⟩, h5, h6⟩
      have h7 := h3 j hj.le e (sub_nonneg.1 h5)
      have h8 : q 2 - 1 = 7 := le_antisymm h6 (by linarith)
      rw [h8, mem_cups_seven_iff]
      exact ⟨j, hj, e⟩
    · intro h5
      obtain ⟨h6, h7⟩ := le_of_mem_cups h5
      have h8 := h' h7 (by linarith)
      have h9 : q 2 - 1 = 7 := le_antisymm h5.1 (by linarith)
      rw [h9, mem_cups_seven_iff] at h5
      exact ⟨h5, by rw [h9]; constructor <;> norm_num⟩
  have h5 : q ∈ capLoop (s + m) n ε ↔ |q 1| ≤ ε ∧ (q 0, q 2 - 1) ∈ cap (2 * (s + m : ℕ) + 1) n :=
    or_iff_right fun h5 => h1 _ ((abs_offset_lt n.lt_succ_self).trans (by norm_num))
      (sub_pos.2 h5.1) (by linarith [h5.2.1]) h5.2.2.2
  simp only [mem_union, mem_lowerLegs_add_one, or_iff_left h2, mem_image_raise_ribbon, hG, hG',
    mem_segments_union, mem_segments_upright, h4, h5, hS, and_or_left]
  simp only [or_assoc, or_comm]

end Sets

section Coordinates

variable {η h₀ b y : ℝ} {i j : ℕ} {z : ℂ}

/-- The distance of a point above the handle from the middle of the handle. -/
theorem abs_flatPoint_sub (hη : 0 < η) (hz : 0 < pageHeight η z) :
    |flatPoint i (1 / 2) η (z, y) 0 - (2 * i + 1)| = pageDistance z := by
  have e : flatPoint i (1 / 2) η (z, y) 0 - (2 * i + 1) = -(z.re / (2 * η * pageHeight η z)) := by
    simp [flatPoint]
  rw [e, abs_neg, abs_div, abs_re hη, abs_of_pos (by positivity)]
  field_simp

/-- The equation of the cap in the coordinates of the page. -/
theorem capFun_eq_zero_iff : capFun b z = 0 ↔
    pageDistance z ^ 2 * flare (13 / 4 - pageHeight (1 / 16) z) =
      b ^ 2 * (13 / 4 - pageHeight (1 / 16) z) := by
  have h0 := (flare_pos (13 / 4 - pageHeight (1 / 16) z)).ne'
  rw [capFun, sub_eq_zero, ← mul_div_assoc, eq_div_iff h0]

/-- Below the height `3 / 2` the cap has the constant distance `b` from the middle of the handle. -/
theorem capFun_eq_zero_iff_of_lt (hb : 0 ≤ b) (hz : pageHeight (1 / 16) z < 3 / 2) :
    capFun b z = 0 ↔ pageDistance z = b := by
  rw [capFun_eq_zero_iff, flare_of_one_le (by linarith), mul_left_inj' (by linarith),
    pow_left_inj₀ (pageDistance_nonneg z) hb two_ne_zero]

/-- Below its least height there is no point of a cup. -/
theorem cupFun_ne_zero (hb : 0 < b) (hz : pageHeight (1 / 16) z < h₀) : cupFun b h₀ z ≠ 0 := by
  have h1 := mul_pos (pow_pos hb 2) (sub_pos.2 hz)
  rw [cupFun, flare_of_nonpos (by linarith)]
  nlinarith [sq_nonneg (pageDistance z)]

/-- The cap in space is the zero set of the function `capFun` in the coordinates of the page. -/
theorem flatPoint_mem_cap_iff (hz : 7 / 5 < pageHeight (1 / 16) z) :
    (flatPoint i (1 / 2) (1 / 16) (z, y) 0, flatPoint i (1 / 2) (1 / 16) (z, y) 2 - 1) ∈
      cap (2 * i + 1) n ↔ capFun (half n n) z = 0 := by
  have e : flatPoint i (1 / 2) (1 / 16) (z, y) 2 - 1 = pageHeight (1 / 16) z - 5 / 4 := by
    show 1 / 2 + pageHeight (1 / 16) z - 3 / 4 - 1 = _
    ring
  have e' : 2 - (pageHeight (1 / 16) z - 5 / 4) = 13 / 4 - pageHeight (1 / 16) z := by ring
  rw [mem_cap_iff, ← sq_abs, abs_flatPoint_sub (by norm_num) (by linarith), e, e',
    capFun_eq_zero_iff, and_iff_right (by linarith)]

/-- The cups in space are the zero sets of the functions `cupFun` in the coordinates of the page. -/
theorem flatPoint_mem_cups_iff (hz : 7 / 5 < pageHeight (1 / 16) z)
    (hz' : pageHeight (1 / 16) z < 33 / 4) :
    (flatPoint i (1 / 2) (1 / 16) (z, y) 0, flatPoint i (1 / 2) (1 / 16) (z, y) 2 - 1) ∈
      cups (2 * i + 1) n ↔ ∃ j < n, cupFun (half n j) (21 / 4 + (j + 1) / (n + 1)) z = 0 := by
  have e : flatPoint i (1 / 2) (1 / 16) (z, y) 2 - 1 = pageHeight (1 / 16) z - 5 / 4 := by
    show 1 / 2 + pageHeight (1 / 16) z - 3 / 4 - 1 = _
    ring
  have e' : ∀ c, pageHeight (1 / 16) z - 5 / 4 - (4 + c) = pageHeight (1 / 16) z - (21 / 4 + c) :=
    fun c => by ring
  rw [mem_cups_iff, ← sq_abs, abs_flatPoint_sub (by norm_num) (by linarith), e,
    and_iff_right (by linarith)]
  simp only [e', cupFun, sub_eq_zero]

end Coordinates

/-- **The framed link in the chart**: the legs on the last handle and the strands above them are the
curves of constant distance from the middle of the handle, and the innermost ones end in the cap. -/
theorem pageChart_mem_iff {W : Handlebody s t} {S : FramedTangleB a c}
    (hS : 7 ≤ S.height) (hX : ∀ x ∈ X, x < 2 * (s + m : ℕ))
    (hk : k m = n + 1)
    (hG : S.framing = upright (lines X ∪ strands (2 * (s + m : ℕ) + 1) n ∪
      cap (2 * (s + m : ℕ) + 1) n) ∪ G)
    (hG7 : ∀ q ∈ G, ∀ r, |r| ≤ ε → 7 ≤ (q.1 + r • q.2).2.2) (hh : W.height = S.height + 2)
    (hV : W.handles = {φ | ∃ i < m + 1, φ = standardFoot (s + i) (1 / 2)})
    (hW : W.trace = (W.region.outside : Set Space) ∩
      (lowerLegs s (m + 1) k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t W.height ε))
    (x₀ : W.region.Front) {z : ℂ} (hz : z ∈ pageDomain) (y : ℝ) :
    pageChart W.region (s + m) (1 / 2) (1 / 16) x₀ (z, y) ∈ W.link ↔
      |y| ≤ ε ∧ ((∃ j < n, pageDistance z = half n j) ∨ capFun (half n n) z = 0) := by
  have hP := isPage_standing (W := W.toOneHandlebody) (by linarith) hV
  obtain ⟨⟨q, hq⟩, e⟩ := W.region.surjective_toFront
    (pageChart W.region (s + m) (1 / 2) (1 / 16) x₀ (z, y))
  rw [← Region.point_of_mem (x₀ := x₀) hq] at e
  rw [← e, ← SetLike.mem_coe, ← Region.mem_trace_iff_point hq]
  have h1 : q ∈ W.region.trace W.link ↔
      q ∈ lowerLegs s (m + 1) k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t (S.height + 2) ε := by
    rw [← hh]
    exact (Set.ext_iff.1 hW q).trans (and_iff_right hq)
  rw [h1]
  obtain ⟨h2, h3, b, u, hu, rfl⟩ | ⟨h2, rfl⟩ := hP.exists_of_pageChart_eq (by norm_num) hz hq e.symm
  · rw [legPoint_mem_iff hX hG7 hS hk hG h3 hu, sub_sub_cancel,
      capFun_eq_zero_iff_of_lt (by linarith [(half_mem (le_refl n)).1]) h2]
  · obtain ⟨h3, h4, h5⟩ := flatPoint_mem (i := s + m) (Z := 1 / 2) (p := (z, y)) (by norm_num) h2
    rw [mem_iff_of_far hX hG7 hS hG h3 (by linarith) (by linarith),
      abs_flatPoint_sub (by norm_num) (by linarith [h2.1]), flatPoint_mem_cap_iff h2.1]
    rfl

/-- **The framed link after the slides**: if in the chart of the page the strands above the last
handle have become cups, the framed link consists of the loop through this handle and of the
standard form over the other handles. -/
theorem trace_slid {W : Handlebody s t} {S : FramedTangleB a c} {S' : FramedTangleB a' c'}
    (hS : 7 ≤ S.height) (hS' : S'.height = S.height) (hX : ∀ x ∈ X, x < 2 * (s + m : ℕ))
    (hG : S.framing = upright (lines X ∪ strands (2 * (s + m : ℕ) + 1) n ∪
      cap (2 * (s + m : ℕ) + 1) n) ∪ G)
    (hG' : S'.framing = upright (lines X ∪ cups (2 * (s + m : ℕ) + 1) n) ∪ G)
    (hG7 : ∀ q ∈ G, ∀ r, |r| ≤ ε → 7 ≤ (q.1 + r • q.2).2.2) (hh : W.height = S.height + 2)
    (hV : W.handles = {φ | ∃ i < m + 1, φ = standardFoot (s + i) (1 / 2)})
    (hW : W.trace = (W.region.outside : Set Space) ∩
      (lowerLegs s (m + 1) k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t W.height ε))
    {x₀ : W.region.Front} {L : FramedLink (𝓡 3) W.region.Front}
    (hL : ∀ z ∈ pageDomain, ∀ y, pageChart W.region (s + m) (1 / 2) (1 / 16) x₀ (z, y) ∈ L ↔
      |y| ≤ ε ∧ ((∃ j < n, cupFun (half n j) (21 / 4 + (j + 1) / (n + 1)) z = 0) ∨
        capFun (half n n) z = 0))
    (hL' : ∀ x, x ∉ pageChart W.region (s + m) (1 / 2) (1 / 16) x₀ '' (pageDomain ×ˢ univ) →
      (x ∈ L ↔ x ∈ W.link)) :
    (W.withLink L).trace = ((W.region.outside : Set Space) ∩
      (lowerLegs s m k ε ∪ raise 1 '' ribbon ε S' ∪ upperLegs t W.height ε)) ∪
      (W.region.outside : Set Space) ∩ capLoop (s + m) n ε := by
  have hP := isPage_standing (W := W.toOneHandlebody) (by linarith) hV
  have hhS : 7 ≤ S'.height := by linarith
  rw [← inter_union_distrib_left, hh, ← hS']
  ext q
  by_cases hq : q ∈ W.region.outside
  swap
  · exact iff_of_false (fun h => hq h.1) fun h => hq h.1
  refine Iff.trans ?_ (and_iff_right hq).symm
  refine (Region.mem_trace_iff_point (x₀ := x₀) hq).trans ?_
  by_cases hi : W.region.point x₀ q ∈
      pageChart W.region (s + m) (1 / 2) (1 / 16) x₀ '' (pageDomain ×ˢ univ)
  · obtain ⟨⟨z, y⟩, ⟨hz, -⟩, e⟩ := hi
    rw [← e]
    refine (hL z hz y).trans ?_
    obtain ⟨h2, h3, b, u, hu, rfl⟩ | ⟨h2, rfl⟩ := hP.exists_of_pageChart_eq (by norm_num) hz hq e
    · have h4 : ¬∃ j < n, cupFun (half n j) (21 / 4 + (j + 1) / (n + 1)) z = 0 := by
        rintro ⟨j, hj, h5⟩
        have h6 : (0 : ℝ) ≤ (j + 1) / (n + 1) := by positivity
        exact cupFun_ne_zero (by linarith [(half_mem hj.le).1]) (by linarith) h5
      rw [legPoint_mem_slid_iff hX hG7 hhS hG' h3 hu, sub_sub_cancel, or_iff_right h4,
        capFun_eq_zero_iff_of_lt (by linarith [(half_mem (le_refl n)).1]) h2]
    · obtain ⟨h3, h4, h5⟩ := flatPoint_mem (i := s + m) (Z := 1 / 2) (p := (z, y)) (by norm_num) h2
      rw [mem_slid_iff_of_far hX hG7 hhS hG' h3 (by linarith) (by linarith),
        flatPoint_mem_cap_iff h2.1, flatPoint_mem_cups_iff h2.1 h2.2.1]
      rfl
  · refine (hL' _ hi).trans ?_
    rw [← SetLike.mem_coe, ← Region.mem_trace_iff_point hq]
    refine ((Set.ext_iff.1 hW q).trans (and_iff_right hq)).trans ?_
    rw [hh, mem_iff_mem_slid hS' hG hG' ?_ ?_]
    · rintro b x hx u hu rfl
      exact hi (hP.legPoint_mem_image (by norm_num) x₀ hx hu hq)
    · intro h1 h2
      by_contra! h3
      exact hi (IsPage.point_mem_image (by norm_num) x₀ h1 h2 (by linarith))

end FurtherNotions.KirbyErase
