/-
The saddle sheet over a standard antiparallel bigon is a disc.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMoveDiscs

/-!
# The saddle sheet over a standard antiparallel bigon

Below the height one quarter stand walls over the two straight strands, above it walls over the
two arcs that turn back at the bottom and at the top, and the height one quarter is filled between
the strands.  This sheet is a disc: a point of an octagon in the plane is read by two clamped
coordinates, a place on the four short corner segments and how far it is below or above the middle
height, and every point of the sheet has exactly one such reading.

* `FloerLinks.StandardAntiBigon.saddleSheet`: the sheet.
* `FloerLinks.StandardAntiBigon.mem_saddleRegion_iff`: the region between the strands.
* `FloerLinks.StandardAntiBigon.isDisc_saddleSheet`: the sheet is a disc.
-/

open GlFoam GlFoam.Witness

namespace FloerLinks.StandardAntiBigon

open FoamCat
open FoamCat.StandardBigon (bump bump_eq bump_le strandPath)

/-- The two straight strands in the disc. -/
noncomputable def straightLines : Set (ℝ × ℝ) :=
  strandPath bump ∪ strandPath fun y => 24 - bump y

/-- The height of the lower turning arc over a point of the lower edge. -/
noncomputable def turnHeight (x : ℝ) : ℝ := min 3 (min (x / 2) (12 - x / 2))

/-- The two turning arcs in the disc, one at the bottom and one at the top. -/
noncomputable def turnArcs : Set (ℝ × ℝ) :=
  (fun x => (x, turnHeight x)) '' Set.Icc 0 24 ∪ (fun x => (x, 32 - turnHeight x)) '' Set.Icc 0 24

/-- The gauge of the octagon round the bigon about its middle. -/
noncomputable def octagonGauge (w : ℝ × ℝ) : ℝ :=
  max (|w.1| / 12) (max (|w.2| / 7) ((|w.1| + 2 * |w.2|) / 20))

/-- The middle of the disc. -/
noncomputable def middle : ℝ × ℝ := intPoint (12, 16)

/-- The octagon round the smoothed bigon, filled. -/
def octagonPlate : Set (ℝ × ℝ) := {q | octagonGauge (q - middle) ≤ 1}

/-- The octagon round the smoothed bigon. -/
def octagonRim : Set (ℝ × ℝ) := {q | octagonGauge (q - middle) = 1}

/-- The twelve-gon between the straight strands: a box and the octagon. -/
def saddleRegion : Set (ℝ × ℝ) :=
  {q | |q.1 - 12| ≤ 6 ∧ |q.2 - 16| ≤ 13} ∪ octagonPlate

/-- The sheet of the saddle, squeezed below the height one half, and the walls above it. -/
def saddleSheet : Set ((ℝ × ℝ) × ℝ) :=
  straightLines ×ˢ Set.Icc 0 (1 / 4) ∪ saddleRegion ×ˢ {(1 / 4 : ℝ)} ∪
    turnArcs ×ˢ Set.Icc (1 / 4) 1

/-- The octagon by three inequalities. -/
theorem mem_octagonPlate_iff {q : ℝ × ℝ} : q ∈ octagonPlate ↔
    |q.1 - 12| ≤ 12 ∧ |q.2 - 16| ≤ 7 ∧ |q.1 - 12| + 2 * |q.2 - 16| ≤ 20 := by
  simp only [octagonPlate, Set.mem_ofPred_eq, octagonGauge, middle, intPoint, max_le_iff,
    Prod.fst_sub, Prod.snd_sub, Int.cast_ofNat]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **The region between the strands** is what lies between their two graphs. -/
theorem mem_saddleRegion_iff {q : ℝ × ℝ} :
    q ∈ saddleRegion ↔ |q.2 - 16| ≤ 13 ∧ |q.1 - 12| ≤ 12 - bump q.2 := by
  obtain ⟨x, y⟩ := q
  have hb := bump_le y
  have ha := abs_le.1 (le_refl |y - 16|)
  simp only [saddleRegion, Set.mem_union, Set.mem_ofPred_eq, mem_octagonPlate_iff]
  refine ⟨?_, fun ⟨hv, hu⟩ => ?_⟩
  · rintro (⟨hu, hv⟩ | ⟨hu, hv, huv⟩)
    · exact ⟨hv, by linarith⟩
    · obtain ⟨h₁, h₂⟩ := abs_le.1 hv
      refine ⟨by linarith, ?_⟩
      rcases le_total y 12 with h | h
      · rw [bump_eq.2.2.1 ⟨by linarith, h⟩]; linarith
      rcases le_total y 20 with h' | h'
      · rw [bump_eq.2.2.2.1 ⟨h, h'⟩]; linarith
      · rw [bump_eq.2.2.2.2.1 ⟨h', by linarith⟩]; linarith
  · obtain ⟨h₁, h₂⟩ := abs_le.1 hv
    rcases le_total y 9 with h | h
    · rw [bump_eq.2.1 ⟨by linarith, h⟩] at hu
      exact .inl ⟨by linarith, hv⟩
    rcases le_total 23 y with h' | h'
    · rw [bump_eq.2.2.2.2.2.1 ⟨h', by linarith⟩] at hu
      exact .inl ⟨by linarith, hv⟩
    refine .inr ⟨?_, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩ <;>
      rcases le_total y 12 with k | k <;> rcases le_total y 20 with k' | k' <;>
      rcases abs_cases (y - 16) with ⟨e, -⟩ | ⟨e, -⟩ <;> first
        | (rw [bump_eq.2.2.1 ⟨h, k⟩] at hu; linarith)
        | (rw [bump_eq.2.2.2.1 ⟨k, k'⟩] at hu; linarith)
        | (rw [bump_eq.2.2.2.2.1 ⟨k', h'⟩] at hu; linarith)

/-- The bump at the ends of the corner segments. -/
theorem bump_corner {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    bump (3 - 3 * s) = 6 - 6 * s ∧ bump (29 + 3 * s) = 6 - 6 * s := by
  rw [bump_eq.1 ⟨by linarith, by linarith⟩, bump_eq.2.2.2.2.2.2 ⟨by linarith, by linarith⟩]
  constructor <;> ring

/-- A coordinate cut off at `-1` and `1`. -/
noncomputable def clamp (x : ℝ) : ℝ := max (-1) (min 1 x)

/-- The place on a corner segment of a point at the distances `a`, `b` from the middle square. -/
noncomputable def corner (a b : ℝ) : ℝ :=
  max 0 (min (2 * a) (min (2 * b) (2 / 3 * (a + b))))

/-- How far such a point is on the side of `a`. -/
noncomputable def excess (a b : ℝ) : ℝ := max 0 (min a (2 * (a - b)))

/-- The point of the sheet read at a point of the plane. -/
noncomputable def sheetMap (w : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  let a := |w.1| - 1
  let b := |w.2| - 1
  let y := 16 + clamp w.2 * (13 + 3 * corner a b)
  ((12 + clamp w.1 * (12 - bump y), y), 1 / 4 - excess a b / 4 + 3 * (excess b a / 4))

/-- The octagon of readings. -/
def readings : Set (ℝ × ℝ) := {w | |w.1| ≤ 2 ∧ |w.2| ≤ 2 ∧ |w.1| + |w.2| ≤ 7 / 2}

/-- The corner place does not depend on the order. -/
theorem corner_comm (a b : ℝ) : corner b a = corner a b := by
  rw [corner, corner, min_left_comm, add_comm b a]

/-- On the side of `a` there are three cases. -/
theorem corner_excess_of_le {a b : ℝ} (h : b ≤ a) :
    excess b a = 0 ∧
      (b ≤ 0 ∧ corner a b = 0 ∧ excess a b = max a 0 ∨
        0 ≤ b ∧ 2 * b ≤ a ∧ corner a b = 2 * b ∧ excess a b = a ∨
        0 ≤ b ∧ a ≤ 2 * b ∧ corner a b = 2 / 3 * (a + b) ∧ excess a b = 2 * (a - b)) := by
  refine ⟨max_eq_left (min_le_iff.2 (.inr (by linarith))), ?_⟩
  rcases le_total b 0 with hb | hb
  · refine .inl ⟨hb, max_eq_left (min_le_iff.2 (.inr (min_le_iff.2 (.inl (by linarith))))), ?_⟩
    rcases le_total a 0 with ha | ha
    · rw [excess, max_eq_right ha, max_eq_left (min_le_iff.2 (.inl ha))]
    · rw [excess, max_eq_left ha, min_eq_left (by linarith), max_eq_right ha]
  rcases le_total (2 * b) a with hab | hab
  · refine .inr (.inl ⟨hb, hab, ?_, ?_⟩)
    · rw [corner, min_eq_left (by linarith : 2 * b ≤ 2 / 3 * (a + b)),
        min_eq_right (by linarith : 2 * b ≤ 2 * a), max_eq_right (by linarith)]
    · rw [excess, min_eq_left (by linarith), max_eq_right (by linarith)]
  · refine .inr (.inr ⟨hb, hab, ?_, ?_⟩)
    · rw [corner, min_eq_right (by linarith : 2 / 3 * (a + b) ≤ 2 * b),
        min_eq_right (by linarith : 2 / 3 * (a + b) ≤ 2 * a), max_eq_right (by linarith)]
    · rw [excess, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- **The positive part of a distance is read off** from the place and the two excesses. -/
theorem max_zero_eq (a b : ℝ) : max a 0 =
    max (excess a b)
      (max (corner a b / 2) (3 * corner a b / 4 + excess a b / 4 - excess b a / 4)) := by
  rcases le_total b a with h | h
  · obtain ⟨hq, h⟩ := corner_excess_of_le h
    rcases h with ⟨hb, hs, hp⟩ | ⟨hb, hab, hs, hp⟩ | ⟨hb, hab, hs, hp⟩ <;> rw [hq, hs, hp]
    · refine (max_eq_left (max_le ?_ ?_)).symm <;> linarith [le_max_right a 0]
    · rw [max_eq_left (by linarith : 0 ≤ a)]
      refine (max_eq_left (max_le ?_ ?_)).symm <;> linarith
    · rw [max_eq_left (by linarith : 0 ≤ a), max_eq_right (a := 2 / 3 * (a + b) / 2) (by linarith),
        max_eq_right (by linarith)]
      ring
  · obtain ⟨hq, h⟩ := corner_excess_of_le h
    rw [corner_comm a b] at h
    rcases h with ⟨ha, hs, hp⟩ | ⟨ha, hab, hs, hp⟩ | ⟨ha, hab, hs, hp⟩ <;> rw [hq, hs, hp]
    · rw [max_eq_right ha]
      refine (max_eq_left (max_le ?_ ?_)).symm <;> linarith [le_max_right b 0]
    · rw [max_eq_left ha, max_eq_left (a := 2 * a / 2) (by linarith),
        max_eq_right (by linarith)]
      ring
    · rw [max_eq_left ha, max_eq_right (a := 2 / 3 * (b + a) / 2) (by linarith),
        max_eq_right (by linarith)]
      ring

/-- Place and excess see only the positive parts. -/
theorem corner_excess_max_zero (a b : ℝ) :
    corner (max a 0) (max b 0) = corner a b ∧ excess (max a 0) (max b 0) = excess a b := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
    exact ⟨((max_eq_left (min_le_iff.2 (.inl (by linarith)))).trans
      (max_eq_left (min_le_iff.2 (.inl (by linarith)))).symm),
      ((max_eq_left (min_le_iff.2 (.inl le_rfl))).trans
        (max_eq_left (min_le_iff.2 (.inl ha))).symm)⟩
  · rw [max_eq_right ha, max_eq_left hb]
    exact ⟨((max_eq_left (min_le_iff.2 (.inl (by linarith)))).trans
      (max_eq_left (min_le_iff.2 (.inl (by linarith)))).symm),
      ((max_eq_left (min_le_iff.2 (.inl le_rfl))).trans
        (max_eq_left (min_le_iff.2 (.inl ha))).symm)⟩
  · rw [max_eq_left ha, max_eq_right hb]
    refine ⟨((max_eq_left (min_le_iff.2 (.inr (min_le_iff.2 (.inl (by linarith)))))).trans
      (max_eq_left (min_le_iff.2 (.inr (min_le_iff.2 (.inl (by linarith)))))).symm), ?_⟩
    rw [excess, excess, min_eq_left (by linarith), min_eq_left (by linarith)]
  · rw [max_eq_left ha, max_eq_left hb]
    exact ⟨rfl, rfl⟩

/-- Place and excess lie between zero and one for readings, and vanish together as they should. -/
theorem corner_excess_bounds {a b : ℝ} (ha : a ≤ 1) (hab : a + b ≤ 3 / 2) :
    corner a b ∈ Set.Icc (0 : ℝ) 1 ∧ excess a b ∈ Set.Icc (0 : ℝ) 1 ∧
      (0 < corner a b → 0 < a ∧ 0 < b) ∧ (0 < excess a b → 0 < a ∧ excess b a = 0) := by
  refine ⟨⟨le_max_left _ _, max_le zero_le_one ?_⟩,
    ⟨le_max_left _ _, max_le zero_le_one ((min_le_left _ _).trans ha)⟩, fun h => ?_, fun h => ?_⟩
  · linarith [min_le_right (2 * a) (min (2 * b) (2 / 3 * (a + b))),
      min_le_right (2 * b) (2 / 3 * (a + b))]
  · have h' := (lt_max_iff.1 h).resolve_left (lt_irrefl 0)
    simp only [lt_min_iff] at h'
    exact ⟨by linarith, by linarith⟩
  · have h' := (lt_max_iff.1 h).resolve_left (lt_irrefl 0)
    simp only [lt_min_iff] at h'
    exact ⟨h'.1, max_eq_left (min_le_iff.2 (.inr (by linarith)))⟩

/-- A clamped coordinate and what is beyond it. -/
theorem clamp_facts (x : ℝ) :
    |clamp x| ≤ 1 ∧ (0 < |x| - 1 → |clamp x| = 1) ∧ clamp x * (1 + max (|x| - 1) 0) = x := by
  have hc : |clamp x| ≤ 1 :=
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  rcases le_total |x| 1 with h | h
  · obtain ⟨h₁, h₂⟩ := abs_le.1 h
    refine ⟨hc, fun h' => absurd h' (by linarith), ?_⟩
    rw [clamp, min_eq_right h₂, max_eq_right h₁, max_eq_right (by linarith)]
    ring
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ |x| - 1)]
    rcases abs_cases x with ⟨e, hx⟩ | ⟨e, hx⟩
    · have he : clamp x = 1 := by
        rw [clamp, min_eq_left (by linarith), max_eq_right (by norm_num)]
      exact ⟨hc, fun _ => by rw [he, abs_one], by rw [he, e]; ring⟩
    · have he : clamp x = -1 := by
        rw [clamp, min_eq_right (by linarith), max_eq_left (by linarith)]
      exact ⟨hc, fun _ => by rw [he, abs_neg, abs_one], by rw [he, e]; ring⟩

/-- **Readings give points of the sheet.** -/
theorem sheetMap_mem {w : ℝ × ℝ} (hw : w ∈ readings) : sheetMap w ∈ saddleSheet := by
  obtain ⟨h₁, h₂, h₃⟩ := hw
  obtain ⟨hξ, hξ', -⟩ := clamp_facts w.1
  obtain ⟨hη, hη', -⟩ := clamp_facts w.2
  simp only [sheetMap]
  set a := |w.1| - 1
  set b := |w.2| - 1
  obtain ⟨hs, hp, hs', hp'⟩ := corner_excess_bounds (a := a) (b := b) (by linarith) (by linarith)
  obtain ⟨-, hq, -, hq'⟩ := corner_excess_bounds (a := b) (b := a) (by linarith) (by linarith)
  set s := corner a b
  set ξ := clamp w.1
  set η := clamp w.2
  have hy : |η * (13 + 3 * s)| ≤ 16 := by
    rw [abs_mul, abs_of_pos (a := 13 + 3 * s) (by linarith [hs.1])]
    nlinarith [abs_nonneg η, hs.1, hs.2]
  obtain ⟨hy₁, hy₂⟩ := abs_le.1 hy
  by_cases hc : 0 < excess b a
  · obtain ⟨hb, hP⟩ := hq' hc
    rw [hP]
    refine .inr ⟨?_, by constructor <;> linarith [hq.2]⟩
    have hbump : bump (16 + η * (13 + 3 * s)) = 6 - 6 * s := by
      rcases eq_or_eq_neg_of_abs_eq (hη' hb) with e | e <;> rw [e]
      · rw [show 16 + 1 * (13 + 3 * s) = 29 + 3 * s by ring]; exact (bump_corner hs.1 hs.2).2
      · rw [show 16 + -1 * (13 + 3 * s) = 3 - 3 * s by ring]; exact (bump_corner hs.1 hs.2).1
    rw [hbump, show 12 - (6 - 6 * s) = 6 + 6 * s by ring]
    have hx : |ξ * (6 + 6 * s)| ≤ 12 := by
      rw [abs_mul, abs_of_pos (a := 6 + 6 * s) (by linarith [hs.1])]
      nlinarith [abs_nonneg ξ, hs.1, hs.2]
    obtain ⟨hx₁, hx₂⟩ := abs_le.1 hx
    have hh : turnHeight (12 + ξ * (6 + 6 * s)) = 3 - 3 * s := by
      rcases eq_or_lt_of_le hs.1 with h | h
      · obtain ⟨q₁, q₂⟩ := abs_le.1 hξ
        rw [← h, turnHeight, min_eq_left (le_min (by linarith) (by linarith))]
        ring
      · rcases eq_or_eq_neg_of_abs_eq (hξ' (hs' h).1) with e | e <;> rw [e, turnHeight]
        · rw [min_eq_right (min_le_iff.2 (.inr (by linarith))), min_eq_right (by linarith)]
          ring
        · rw [min_eq_right (min_le_iff.2 (.inl (by linarith))), min_eq_left (by linarith)]
          ring
    rcases eq_or_eq_neg_of_abs_eq (hη' hb) with e | e
    · exact .inr ⟨12 + ξ * (6 + 6 * s), ⟨by linarith, by linarith⟩,
        Prod.ext rfl (by simp only [hh, e]; ring)⟩
    · exact .inl ⟨12 + ξ * (6 + 6 * s), ⟨by linarith, by linarith⟩,
        Prod.ext rfl (by simp only [hh, e]; ring)⟩
  rw [le_antisymm (not_lt.1 hc) hq.1]
  by_cases hc' : 0 < excess a b ∨ 0 < s
  · have ha : 0 < a := hc'.elim (fun h => (hp' h).1) fun h => (hs' h).1
    refine .inl (.inl ⟨?_, by constructor <;> linarith [hp.1, hp.2]⟩)
    have hy' : 16 + η * (13 + 3 * s) ∈ Set.Icc (0 : ℝ) 32 := ⟨by linarith, by linarith⟩
    rcases eq_or_eq_neg_of_abs_eq (hξ' ha) with e | e <;> rw [e]
    · exact .inr ⟨_, hy', Prod.ext (by ring) rfl⟩
    · exact .inl ⟨_, hy', Prod.ext (by ring) rfl⟩
  push Not at hc'
  rw [le_antisymm hc'.1 hp.1, le_antisymm hc'.2 hs.1]
  refine .inl (.inr ⟨mem_saddleRegion_iff.2 ⟨?_, ?_⟩, by norm_num⟩)
  · simp only [add_sub_cancel_left, mul_zero, add_zero, abs_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 13)]
    linarith
  · simp only [add_sub_cancel_left, abs_mul, mul_zero, add_zero]
    have hb := bump_le (16 + η * 13)
    rw [abs_of_pos (a := 12 - bump (16 + η * 13)) (by linarith)]
    exact mul_le_of_le_one_left (by linarith) hξ

/-- Place and excesses with given values. -/
theorem corner_excess_of_values {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) :
    let a := max p (max (s / 2) (3 * s / 4 + p / 4))
    let b := max (s / 2) (3 * s / 4 - p / 4)
    max (0 : ℝ) (max (s / 2) (3 * s / 4 - p / 4)) = b ∧
      corner a b = s ∧ excess a b = p ∧ excess b a = 0 := by
  intro a b
  refine ⟨max_eq_right ((by linarith : (0 : ℝ) ≤ s / 2).trans (le_max_left _ _)), ?_⟩
  rcases le_total s p with h | h
  · have ea : a = p := max_eq_left (max_le (by linarith) (by linarith))
    have eb : b = s / 2 := max_eq_left (by linarith)
    rw [ea, eb]
    obtain ⟨hq, hc⟩ := corner_excess_of_le (a := p) (b := s / 2) (by linarith)
    refine ⟨?_, ?_, hq⟩ <;>
      rcases hc with ⟨k, hc, he⟩ | ⟨k, k', hc, he⟩ | ⟨k, k', hc, he⟩ <;>
      simp only [hc, he, max_eq_left hp] <;> linarith
  · have ea : a = 3 * s / 4 + p / 4 := by
      show max p _ = _
      rw [max_eq_right (a := s / 2) (by linarith), max_eq_right (by linarith)]
    have eb : b = 3 * s / 4 - p / 4 := max_eq_right (by linarith)
    rw [ea, eb]
    obtain ⟨hq, hc⟩ :=
      corner_excess_of_le (a := 3 * s / 4 + p / 4) (b := 3 * s / 4 - p / 4) (by linarith)
    refine ⟨?_, ?_, hq⟩ <;>
      rcases hc with ⟨k, hc, he⟩ | ⟨k, k', hc, he⟩ | ⟨k, k', hc, he⟩ <;>
      simp only [hc, he, max_eq_left (a := 3 * s / 4 + p / 4) (b := 0) (by linarith)] <;> linarith

/-- **Every admissible reading is one of a point of the octagon.** -/
theorem exists_reading {ξ η s p q : ℝ} (hξ : |ξ| ≤ 1) (hη : |η| ≤ 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hpq : p = 0 ∨ q = 0) (hξ' : 0 < p ∨ 0 < s → |ξ| = 1) (hη' : 0 < q ∨ 0 < s → |η| = 1) :
    ∃ w ∈ readings, clamp w.1 = ξ ∧ clamp w.2 = η ∧ corner (|w.1| - 1) (|w.2| - 1) = s ∧
      excess (|w.1| - 1) (|w.2| - 1) = p ∧ excess (|w.2| - 1) (|w.1| - 1) = q := by
  set a := max p (max (s / 2) (3 * s / 4 + p / 4 - q / 4)) with hadef
  set b := max q (max (s / 2) (3 * s / 4 + q / 4 - p / 4)) with hbdef
  have values : corner a b = s ∧ excess a b = p ∧ excess b a = q := by
    rcases hpq with rfl | rfl
    · obtain ⟨e, h₁, h₂, h₃⟩ := corner_excess_of_values hs.1 hq.1
      rw [corner_comm] at h₁
      simp only [hadef, hbdef, zero_div, add_zero, sub_zero, e]
      exact ⟨h₁, h₃, h₂⟩
    · obtain ⟨e, h⟩ := corner_excess_of_values hs.1 hp.1
      simp only [hadef, hbdef, zero_div, add_zero, sub_zero, e]
      exact h
  have ha : a ≤ 1 := max_le hp.2
    (max_le (by linarith [hs.2]) (by linarith [hs.2, hp.2, hq.1]))
  have hb : b ≤ 1 := max_le hq.2
    (max_le (by linarith [hs.2]) (by linarith [hs.2, hp.1, hq.2]))
  have hab : a + b ≤ 3 / 2 := by
    have := hs.2; have := hp.2; have := hq.2; have := hp.1; have := hq.1
    rcases max_choice p (max (s / 2) (3 * s / 4 + p / 4 - q / 4)) with e | e <;>
      rcases max_choice (s / 2) (3 * s / 4 + p / 4 - q / 4) with e' | e' <;>
      rcases max_choice q (max (s / 2) (3 * s / 4 + q / 4 - p / 4)) with f | f <;>
      rcases max_choice (s / 2) (3 * s / 4 + q / 4 - p / 4) with f' | f' <;>
      rcases hpq with k | k <;> linarith
  have ha₀ : 0 ≤ a := hp.1.trans (le_max_left _ _)
  have hb₀ : 0 ≤ b := hq.1.trans (le_max_left _ _)
  have lift : ∀ {c e : ℝ}, |e| ≤ 1 → 0 ≤ c → (0 < c → |e| = 1) →
      clamp (e * (1 + c)) = e ∧ max (|e * (1 + c)| - 1) 0 = c ∧ |e * (1 + c)| ≤ 1 + c := by
    intro c e he hc he'
    obtain ⟨h₁, h₂⟩ := abs_le.1 he
    rw [abs_mul, abs_of_pos (a := 1 + c) (by linarith)]
    refine ⟨?_, ?_, mul_le_of_le_one_left (by linarith) he⟩
    · rcases hc.eq_or_lt with rfl | hc
      · rw [add_zero, mul_one, clamp, min_eq_right h₂, max_eq_right h₁]
      rcases eq_or_eq_neg_of_abs_eq (he' hc) with rfl | rfl
      · rw [clamp, min_eq_left (by linarith), max_eq_right (by norm_num)]
      · rw [clamp, min_eq_right (by linarith), max_eq_left (by linarith)]
    · rcases hc.eq_or_lt with rfl | hc
      · rw [max_eq_right (by linarith)]
      · rw [he' hc, max_eq_left (by linarith)]; ring
  obtain ⟨e₁, f₁, g₁⟩ := lift hξ ha₀ fun h => hξ' (by
    by_contra! hn
    exact absurd h (not_lt.2 (max_le hn.1 (max_le (by linarith) (by linarith [hq.1])))))
  obtain ⟨e₂, f₂, g₂⟩ := lift hη hb₀ fun h => hη' (by
    by_contra! hn
    exact absurd h (not_lt.2 (max_le hn.1 (max_le (by linarith) (by linarith [hp.1])))))
  refine ⟨(ξ * (1 + a), η * (1 + b)), ⟨by linarith, by linarith, by linarith⟩, e₁, e₂, ?_, ?_, ?_⟩
  · rw [← (corner_excess_max_zero _ _).1, f₁, f₂]; exact values.1
  · rw [← (corner_excess_max_zero _ _).2, f₁, f₂]; exact values.2.1
  · rw [← (corner_excess_max_zero _ _).2, f₁, f₂]; exact values.2.2

/-- The upper end and the lower end of the turning arcs. -/
theorem turnHeight_facts {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 24) :
    turnHeight x ∈ Set.Icc (0 : ℝ) 3 ∧ |x - 12| ≤ 12 - 2 * turnHeight x ∧
      (turnHeight x < 3 → |x - 12| = 12 - 2 * turnHeight x) := by
  obtain ⟨h₀, h₁⟩ := hx
  refine ⟨⟨le_min (by norm_num) (le_min (by linarith) (by linarith)), min_le_left _ _⟩, ?_,
    fun h => ?_⟩
  · have k₁ := (min_le_right 3 (min (x / 2) (12 - x / 2))).trans (min_le_left _ _)
    have k₂ := (min_le_right 3 (min (x / 2) (12 - x / 2))).trans (min_le_right _ _)
    rw [abs_le, turnHeight]
    constructor <;> linarith
  · rw [turnHeight] at h ⊢
    rcases le_total (x / 2) (12 - x / 2) with k | k
    · rw [min_eq_left k] at h ⊢
      have h' := (min_lt_iff.1 h).resolve_left (lt_irrefl 3)
      rw [min_eq_right h'.le, abs_of_nonpos (by linarith)]
      ring
    · rw [min_eq_right k] at h ⊢
      have h' := (min_lt_iff.1 h).resolve_left (lt_irrefl 3)
      rw [min_eq_right h'.le, abs_of_nonneg (by linarith)]
      ring

/-- **The points of the sheet are read.** -/
theorem image_sheetMap : sheetMap '' readings = saddleSheet := by
  refine subset_antisymm (Set.image_subset_iff.2 fun w hw => sheetMap_mem hw) ?_
  have make : ∀ {x y z ξ η s p q : ℝ}, |ξ| ≤ 1 → |η| ≤ 1 → s ∈ Set.Icc (0 : ℝ) 1 →
      p ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → (p = 0 ∨ q = 0) →
      (0 < p ∨ 0 < s → |ξ| = 1) → (0 < q ∨ 0 < s → |η| = 1) → 16 + η * (13 + 3 * s) = y →
      12 + ξ * (12 - bump y) = x → 1 / 4 - p / 4 + 3 * (q / 4) = z →
      ((x, y), z) ∈ sheetMap '' readings := by
    intro x y z ξ η s p q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ hy hx hz
    obtain ⟨w, hw, eξ, eη, es, ep, eq⟩ := exists_reading h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    refine ⟨w, hw, ?_⟩
    simp only [sheetMap, eξ, eη, es, ep, eq, hy, hx, hz]
  rintro ⟨⟨x, y⟩, z⟩ ((⟨hx, hz⟩ | ⟨hx, hz⟩) | ⟨hx, hz⟩)
  · obtain ⟨σ, hσ, hy, hxy⟩ : ∃ σ : ℝ, |σ| = 1 ∧ y ∈ Set.Icc (0 : ℝ) 32 ∧
        12 + σ * (12 - bump y) = x := by
      rcases hx with ⟨y', hy, e⟩ | ⟨y', hy, e⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exacts [⟨-1, by simp, hy, by ring⟩, ⟨1, by simp, hy, by ring⟩]
    set s := max 0 ((|y - 16| - 13) / 3)
    have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by
      have : |y - 16| ≤ 16 := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
      linarith)⟩
    have hd : 0 < 13 + 3 * s := by linarith [hs.1]
    refine make (ξ := σ) (η := (y - 16) / (13 + 3 * s)) (p := 1 - 4 * z) (q := 0) hσ.le ?_ hs
      ⟨by linarith [hz.2], by linarith [hz.1]⟩ ⟨le_rfl, zero_le_one⟩ (.inr rfl) (fun _ => hσ)
      (fun h => ?_) (by field_simp; ring) hxy (by ring)
    · rw [abs_div, abs_of_pos hd, div_le_one hd]
      linarith [le_max_right 0 ((|y - 16| - 13) / 3)]
    · have h' := h.resolve_left (lt_irrefl 0)
      have e : s = (|y - 16| - 13) / 3 :=
        max_eq_right ((lt_max_iff.1 h').resolve_left (lt_irrefl 0)).le
      rw [abs_div, abs_of_pos hd, div_eq_one_iff_eq hd.ne', e]
      ring
  · obtain ⟨hv, hu⟩ := mem_saddleRegion_iff.1 hx
    obtain rfl : z = 1 / 4 := hz
    have hd : 0 < 12 - bump y := by linarith [bump_le y]
    refine make (ξ := (x - 12) / (12 - bump y)) (η := (y - 16) / 13) (s := 0) (p := 0) (q := 0)
      ?_ ?_ ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ (.inl rfl)
      (fun h => absurd h (by simp)) (fun h => absurd h (by simp)) (by field_simp; ring)
      (by field_simp; ring) (by ring)
    · rw [abs_div, abs_of_pos hd, div_le_one hd]; exact hu
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 13), div_le_one (by norm_num)]; exact hv
  · obtain ⟨σ, hσ, hx', hxy⟩ : ∃ σ : ℝ, |σ| = 1 ∧ x ∈ Set.Icc (0 : ℝ) 24 ∧
        16 + σ * (16 - turnHeight x) = y := by
      rcases hx with ⟨x', hx', e⟩ | ⟨x', hx', e⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exacts [⟨-1, by simp, hx', by ring⟩, ⟨1, by simp, hx', by ring⟩]
    obtain ⟨⟨t₀, t₁⟩, hle, heq⟩ := turnHeight_facts hx'
    set s := (3 - turnHeight x) / 3 with hsdef
    have hbump : bump y = 2 * turnHeight x := by
      have hc := bump_corner (s := s) (by linarith) (by linarith)
      rcases eq_or_eq_neg_of_abs_eq hσ with e | e <;> rw [← hxy, e]
      · rw [show 16 + 1 * (16 - turnHeight x) = 29 + 3 * s by rw [hsdef]; ring, hc.2, hsdef]
        ring
      · rw [show 16 + -1 * (16 - turnHeight x) = 3 - 3 * s by rw [hsdef]; ring, hc.1, hsdef]
        ring
    have hd : 0 < 12 - 2 * turnHeight x := by linarith
    refine make (ξ := (x - 12) / (12 - 2 * turnHeight x)) (η := σ) (s := s) (p := 0)
      (q := (4 * z - 1) / 3) ?_ hσ.le ⟨by linarith, by linarith⟩ ⟨le_rfl, zero_le_one⟩
      ⟨by linarith [hz.1], by linarith [hz.2]⟩ (.inl rfl) (fun h => ?_) (fun _ => hσ)
      (by rw [← hxy, hsdef]; ring) (by rw [hbump]; field_simp; ring) (by ring)
    · rw [abs_div, abs_of_pos hd, div_le_one hd]; exact hle
    · rw [abs_div, abs_of_pos hd, div_eq_one_iff_eq hd.ne',
        heq (by linarith [h.resolve_left (lt_irrefl 0)])]

/-- **A point of the sheet has one reading.** -/
theorem injOn_sheetMap : Set.InjOn sheetMap readings := by
  intro w hw w' hw' e
  simp only [sheetMap, Prod.mk.injEq] at e
  obtain ⟨⟨ex, ey⟩, ez⟩ := e
  have key : ∀ w ∈ readings, ∀ y z : ℝ,
      16 + clamp w.2 * (13 + 3 * corner (|w.1| - 1) (|w.2| - 1)) = y →
      1 / 4 - excess (|w.1| - 1) (|w.2| - 1) / 4 + 3 * (excess (|w.2| - 1) (|w.1| - 1) / 4) = z →
      corner (|w.1| - 1) (|w.2| - 1) = max 0 ((|y - 16| - 13) / 3) ∧
        excess (|w.1| - 1) (|w.2| - 1) = max 0 (1 - 4 * z) ∧
        excess (|w.2| - 1) (|w.1| - 1) = max 0 ((4 * z - 1) / 3) := by
    rintro v ⟨h₁, h₂, h₃⟩ y z rfl rfl
    obtain ⟨hs, hp, hs', hp'⟩ :=
      corner_excess_bounds (a := |v.1| - 1) (b := |v.2| - 1) (by linarith) (by linarith)
    obtain ⟨-, hq, -, hq'⟩ :=
      corner_excess_bounds (a := |v.2| - 1) (b := |v.1| - 1) (by linarith) (by linarith)
    obtain ⟨hη, hη', -⟩ := clamp_facts v.2
    refine ⟨?_, ?_, ?_⟩
    · rw [add_sub_cancel_left, abs_mul, abs_of_pos (a := 13 + 3 * _) (by linarith [hs.1])]
      rcases eq_or_lt_of_le hs.1 with h | h
      · rw [← h, max_eq_left (by nlinarith [abs_nonneg (clamp v.2)])]
      · rw [hη' (hs' h).2, max_eq_right (by linarith)]
        ring
    · rcases eq_or_lt_of_le hq.1 with h | h
      · rw [← h, max_eq_right (by linarith [hp.1])]; ring
      · rw [(hq' h).2, max_eq_left (by linarith)]
    · rcases eq_or_lt_of_le hp.1 with h | h
      · rw [← h, max_eq_right (by linarith [hq.1])]; ring
      · rw [(hp' h).2, max_eq_left (by linarith)]
  obtain ⟨s₁, p₁, q₁⟩ := key w hw _ _ rfl rfl
  obtain ⟨s₂, p₂, q₂⟩ := key w' hw' _ _ ey.symm ez.symm
  have es := s₁.trans s₂.symm
  have ep := p₁.trans p₂.symm
  have eq := q₁.trans q₂.symm
  have ha : max (|w.1| - 1) 0 = max (|w'.1| - 1) 0 := by
    rw [max_zero_eq _ (|w.2| - 1), max_zero_eq _ (|w'.2| - 1), es, ep, eq]
  have hb : max (|w.2| - 1) 0 = max (|w'.2| - 1) 0 := by
    rw [max_zero_eq _ (|w.1| - 1), max_zero_eq _ (|w'.1| - 1), corner_comm (|w.1| - 1),
      corner_comm (|w'.1| - 1), es, ep, eq]
  have hd : 0 < 13 + 3 * corner (|w'.1| - 1) (|w'.2| - 1) := by
    rw [s₂]; linarith [le_max_left 0 ((|16 + clamp w.2 *
      (13 + 3 * corner (|w.1| - 1) (|w.2| - 1)) - 16| - 13) / 3)]
  rw [← ey] at ex
  have eη : clamp w.2 = clamp w'.2 := by
    rw [es] at ey
    exact mul_right_cancel₀ hd.ne' (by linarith)
  have eξ : clamp w.1 = clamp w'.1 :=
    mul_right_cancel₀ (by linarith [bump_le (16 + clamp w.2 *
      (13 + 3 * corner (|w.1| - 1) (|w.2| - 1)))] : (12 : ℝ) - bump (16 + clamp w.2 *
        (13 + 3 * corner (|w.1| - 1) (|w.2| - 1))) ≠ 0) (by linarith)
  refine Prod.ext ?_ ?_
  · rw [← (clamp_facts w.1).2.2, ← (clamp_facts w'.1).2.2, eξ, ha]
  · rw [← (clamp_facts w.2).2.2, ← (clamp_facts w'.2).2.2, eη, hb]

/-- The octagon of readings is a compact convex body. -/
theorem readings_body : Convex ℝ readings ∧ IsCompact readings ∧ (interior readings).Nonempty := by
  have hK : Convex ℝ readings := by
    have h : Convex ℝ {t : ℝ | |t| ≤ 2} := by
      simp only [abs_le]
      exact convex_Icc (-2 : ℝ) 2
    intro p hp q hq u v hu hv huv
    obtain ⟨p₁, p₂, p₃⟩ := hp
    obtain ⟨q₁, q₂, q₃⟩ := hq
    refine ⟨h p₁ q₁ hu hv huv, h p₂ q₂ hu hv huv, ?_⟩
    have e₁ := abs_add_le (u • p.1) (v • q.1)
    have e₂ := abs_add_le (u • p.2) (v • q.2)
    simp only [smul_eq_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv] at e₁ e₂
    obtain rfl : v = 1 - u := by linarith
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith
  have hc : IsCompact readings := by
    refine (isCompact_closedBall (0 : ℝ × ℝ) 2).of_isClosed_subset ?_ fun w hw => ?_
    · exact (isClosed_le (f := fun w : ℝ × ℝ => |w.1|) (by fun_prop) continuous_const).inter
        ((isClosed_le (f := fun w : ℝ × ℝ => |w.2|) (by fun_prop) continuous_const).inter
          (isClosed_le (f := fun w : ℝ × ℝ => |w.1| + |w.2|) (by fun_prop) continuous_const))
    · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      exact ⟨hw.1, hw.2.1⟩
  have hne : (interior readings).Nonempty := by
    let U : Set (ℝ × ℝ) := {w | |w.1| < 1} ∩ {w | |w.2| < 1}
    have hU : IsOpen U :=
      (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
    have hsub : U ⊆ readings := fun w (hw : |w.1| < 1 ∧ |w.2| < 1) =>
      ⟨by linarith [hw.1], by linarith [hw.2], by linarith [hw.1, hw.2]⟩
    exact ⟨0, interior_maximal hsub hU ⟨by simp, by simp⟩⟩
  exact ⟨hK, hc, hne⟩

/-- **The saddle sheet is a disc.** -/
theorem isDisc_saddleSheet :
    IsPreconnected saddleSheet ∧ Nonempty (saddleSheet ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) := by
  have hf : Continuous sheetMap := by
    unfold sheetMap clamp corner excess StandardBigon.bump
    fun_prop
  obtain ⟨hK, hc, hne⟩ := readings_body
  rw [← image_sheetMap]
  exact ⟨hK.isPreconnected.image _ hf.continuousOn,
    nonempty_homeomorph_ball hK hc hne hf injOn_sheetMap⟩

end FloerLinks.StandardAntiBigon
