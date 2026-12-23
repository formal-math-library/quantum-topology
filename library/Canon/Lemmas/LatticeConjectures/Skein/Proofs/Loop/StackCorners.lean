/-
The moved loop above the crossing at its vertices.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackRows

/-!
# The moved loop above the crossing

At the end of the move, from the height `15 / 16` up, an end of a chord is the vertical over its
slot, and two ends that meet at a corner are joined by their roll. The roll of a corner keeps to
a short interval round the middle of its place, in which no other point of the vertex stands.

## Main results

* `LatticeConjectures.Skein.ThickGraph.movedLoop_one_exit`,
  `LatticeConjectures.Skein.ThickGraph.movedLoop_one_entry`: the ends of chords above the
  crossing.
* `LatticeConjectures.Skein.ThickGraph.movedLoop_one_corner`: from end to end over a corner.
* `LatticeConjectures.Skein.ThickGraph.cornerBase_pointAcross_separated`,
  `LatticeConjectures.Skein.ThickGraph.cornerBase_separated`: the other points are away from the
  roll of a corner.
* `LatticeConjectures.Skein.ThickGraph.eq_of_topPosition_between`: the two points that a roll
  joins are neighbours above the crossing.
-/

open CombinatorialMapB Set RibbonGraphB Real
open LatticeConjectures.Modular (isExit)
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein

universe u

namespace ThickGraph

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} {G : ThickGraph Γ} {L : PlaquetteCurves Γ P}

/-- A time at which an end of a chord is above the crossing. -/
theorem legHeight_of_crossTime_lt {w : ℝ} (hw : crossTime (15 / 16) < |w|) :
    15 / 16 < legHeight w :=
  lt_of_not_ge fun h => hw.not_ge ((legHeight_le_iff (by norm_num)).1 h)

/-- Up to `81 / 40` the roll of a corner is the vertical over the slot of its exit. -/
theorem rollMove_one_of_le {y : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = true) {w : ℝ}
    (hw : w ∈ Icc (1 : ℝ) (81 / 40)) :
    G.rollMove L 1 y w = (G.slotEnd L y, loweredHeight (legHeight w), 0) := by
  have h1 : 1 ≤ √(6 - w ^ 2) := Real.one_le_sqrt.2 (by nlinarith [hw.1, hw.2])
  have hs : √(6 - w ^ 2) ^ 2 = 6 - w ^ 2 := sq_sqrt (by nlinarith [hw.1, hw.2])
  rw [rollMove_one]
  simp only [cornerCoord, rollTime_of_le hw.2, roll_of_le (show -√(6 - w ^ 2) ≤ -1 by linarith),
    neg_sq, hs, squash_height (show (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num), slotEnd, hy,
    if_true, legHeight]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> ring_nf

/-- From `83 / 40` the roll of a corner is the vertical over the slot of the next entry. -/
theorem rollMove_one_sub {y : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = true) {w : ℝ}
    (hw : w ∈ Icc (1 : ℝ) (81 / 40)) :
    G.rollMove L 1 y (41 / 10 - w) =
      (G.slotEnd L (joinPoint y), loweredHeight (legHeight w), 0) := by
  obtain ⟨-, hjc, hjs⟩ := joinPoint_corner hy
  have hsign : sheetSign (joinPoint y) = -sheetSign y := by
    simp only [sheetSign, hjs]; cases y.2.2.1 <;> simp
  have h1 : 1 ≤ √(6 - w ^ 2) := Real.one_le_sqrt.2 (by nlinarith [hw.1, hw.2])
  have hs : √(6 - w ^ 2) ^ 2 = 6 - w ^ 2 := sq_sqrt (by nlinarith [hw.1, hw.2])
  rw [rollMove_one]
  simp only [cornerCoord, rollTime_of_ge (show 83 / 40 ≤ 41 / 10 - w by linarith [hw.2]),
    sub_sub_cancel, roll_of_ge h1, hs, squash_neg,
    squash_height (show (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num), slotEnd, hjc, if_true,
    legHeight, cornerSlot_joinPoint hy, hsign]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> ring_nf

/-- **The exit of a chord above the crossing.** -/
theorem movedLoop_one_exit (p : P) (k : ℤ) {w : ℝ} (hw : w ∈ Ioo (crossTime (15 / 16)) 2) :
    let x := loopPoint L p k
    G.movedLoop L p 1 (k * (41 / 10) + w) = G.vertexMap (Γ.vert x.1)
        (G.slotEnd L (L.chord x), liftEnd L (L.chord x) (legHeight w), 0) ∧
      G.movedFraming L p 1 (k * (41 / 10) + w) = fderiv ℝ (G.vertexMap (Γ.vert x.1))
        (G.slotEnd L (L.chord x), liftEnd L (L.chord x) (legHeight w), 0) (0, 0, 1) := by
  intro x
  have ha := (crossTime_spec (Y := 15 / 16) (by norm_num)).2.1
  obtain ⟨ek, eo⟩ := loop_split (θ := k * (41 / 10) + w) (k := k)
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  rw [add_sub_cancel_left] at eo
  have hY := legHeight_of_crossTime_lt (show crossTime (15 / 16) < |w| by
    rw [abs_of_pos (by linarith [hw.1])]; exact hw.1)
  simp only [movedLoop, movedFraming, ek, eo, if_pos hw.2, (turn_one _ w).1]
  rw [chordMove_one_of_ge _ (by linarith [hw.1]), endLane_of_high _ hY.le]
  exact ⟨rfl, rfl⟩

/-- **The entry of a chord above the crossing.** -/
theorem movedLoop_one_entry (p : P) (k : ℤ) {w : ℝ} (hw : w ∈ Ico (-2) (-crossTime (15 / 16))) :
    let x := loopPoint L p k
    G.movedLoop L p 1 (k * (41 / 10) + w) = G.vertexMap (Γ.vert x.1)
        (G.slotEnd L x, liftEnd L x (legHeight w), 0) ∧
      G.movedFraming L p 1 (k * (41 / 10) + w) = fderiv ℝ (G.vertexMap (Γ.vert x.1))
        (G.slotEnd L x, liftEnd L x (legHeight w), 0) (0, 0, 1) := by
  intro x
  have ha := (crossTime_spec (Y := 15 / 16) (by norm_num)).2.1
  obtain ⟨ek, eo⟩ := loop_split (θ := k * (41 / 10) + w) (k := k)
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  rw [add_sub_cancel_left] at eo
  have hY := legHeight_of_crossTime_lt (show crossTime (15 / 16) < |w| by
    rw [abs_of_neg (by linarith [hw.2])]; linarith [hw.2])
  simp only [movedLoop, movedFraming, ek, eo, if_pos (show w < 2 by linarith [hw.2]),
    (turn_one _ w).1]
  rw [chordMove_one_of_le _ (by linarith [hw.2]), endLane_of_high _ hY.le]
  exact ⟨rfl, rfl⟩

/-- **Over a corner** the loop is one roll from the crossing of its exit to that of the next
entry. -/
theorem movedLoop_one_corner (p : P) (k : ℤ) (hy : (L.chord (loopPoint L p k)).2.1 = true) {w : ℝ}
    (hw : w ∈ Ioo (crossTime (15 / 16)) (41 / 10 - crossTime (15 / 16))) :
    let y := L.chord (loopPoint L p k)
    G.movedLoop L p 1 (k * (41 / 10) + w) = G.vertexMap (Γ.vert y.1) (G.rollMove L 1 y w) ∧
      G.movedFraming L p 1 (k * (41 / 10) + w) =
        fderiv ℝ (G.vertexMap (Γ.vert y.1)) (G.rollMove L 1 y w) (0, 0, 1) := by
  intro y
  have ha := (crossTime_spec (Y := 15 / 16) (by norm_num)).2.1
  rcases lt_or_ge w 2 with hlt | hge
  · obtain ⟨h₁, h₂⟩ := movedLoop_one_exit (G := G) (L := L) p k (w := w) ⟨hw.1, hlt⟩
    rw [rollMove_one_of_le hy ⟨by linarith [hw.1], by linarith⟩]
    simp only [liftEnd, hy, if_true, ← L.chord_vert (loopPoint L p k)] at h₁ h₂
    exact ⟨h₁, h₂⟩
  rcases lt_or_ge w (21 / 10) with hlt | hge'
  · obtain ⟨ek, eo⟩ := loop_split (θ := k * (41 / 10) + w) (k := k)
      ⟨by linarith, by linarith⟩
    rw [add_sub_cancel_left] at eo
    simp only [movedLoop, movedFraming]
    rw [ek, eo]
    simp only [if_neg (not_lt.2 hge), hy, if_true, y, (turn_one _ w).2.1]
    exact ⟨trivial, trivial⟩
  · obtain ⟨h₁, h₂⟩ := movedLoop_one_entry (G := G) (L := L) p (k + 1) (w := w - 41 / 10)
      ⟨by linarith, by linarith [hw.2]⟩
    obtain ⟨hd, hjc, -⟩ := joinPoint_corner hy
    have e : ((k + 1 : ℤ) : ℝ) * (41 / 10) + (w - 41 / 10) = k * (41 / 10) + w := by
      push_cast; ring
    rw [e, ← joinPoint_chord_loopPoint (L := L) p k] at h₁ h₂
    simp only [liftEnd, hjc, if_true, hd] at h₁ h₂
    have h := rollMove_one_sub (G := G) hy (w := 41 / 10 - w)
      ⟨by linarith [hw.2], by linarith⟩
    rw [sub_sub_cancel, show legHeight (41 / 10 - w) = legHeight (w - 41 / 10) by
      simp only [legHeight]; ring_nf] at h
    rw [h]
    exact ⟨h₁, h₂⟩

/-- The middles of two corners at a vertex that are not the two sides of one corner are apart. -/
theorem cornerBase_pointAcross_separated {p : P} {v : V} {q q' : LoopEnd L p v}
    (hq : q.1.2.1 = true) (hq' : q'.1.2.1 = true) (hne : q'.1 ≠ q.1)
    (hne' : q'.1 ≠ joinPoint q.1) :
    G.collarGap L / 4 ≤
      |cornerBase (G.pointAcross q'.1) - cornerBase (G.pointAcross q.1)| := by
  obtain ⟨hg, -, hsep, -⟩ := G.collarGap_spec L
  obtain ⟨hj, hjc, hjs⟩ := joinPoint_corner hq
  obtain ⟨z, hz, hzb, hzv, hzs, hzc⟩ : ∃ z, z ≠ q'.1 ∧
      G.pointAcross z = G.pointAcross q.1 ∧ Γ.vert q'.1.1 = Γ.vert z.1 ∧
      q'.1.2.2.1 = z.2.2.1 ∧ z.2.1 = true := by
    by_cases hs : q'.1.2.2.1 = q.1.2.2.1
    · exact ⟨q.1, Ne.symm hne, rfl, q'.2.2.trans q.2.2.symm, hs, hq⟩
    · refine ⟨joinPoint q.1, Ne.symm hne', G.pointAcross_joinPoint_corner hq, ?_, ?_, hjc⟩
      · rw [hj]; exact q'.2.2.trans q.2.2.symm
      · rw [hjs]; revert hs; cases q.1.2.2.1 <;> cases q'.1.2.2.1 <;> simp
  have hgap := hsep z q'.1 hzv hzs hz
  rw [hzb] at hgap
  rw [le_abs]
  rcases le_abs'.1 hgap with h | h
  · left
    exact cornerBase_pointAcross_lt hq' (by linarith) hg.le
  · right
    linarith [cornerBase_pointAcross_lt (G := G) (q := q'.1) hq (c := G.collarGap L) h hg.le]

/-- **No other point stands near the roll of a corner**: at a vertex every point of the loop or
of a state above the crossing other than the two sides of a corner is further from the middle of
its place than its roll reaches. -/
theorem cornerBase_separated {p : P} {v : V} (q : LoopEnd L p v) (hq : q.1.2.1 = true)
    (i : StackLabel L p v) (hi : ∀ q', i = Sum.inl q' → q'.1 ≠ q.1 ∧ q'.1 ≠ joinPoint q.1) :
    G.collarGap L / 32 < |G.topPosition i - cornerBase (G.pointAcross q.1)| := by
  obtain ⟨hg, hg', -, hcor, -⟩ := G.collarGap_spec L
  have hfar : ∀ d : D, Γ.vert d = v → ∀ r : ℝ, |r - legPosition Γ G.base d| < 3 / 16 →
      G.collarGap L / 32 < |r - cornerBase (G.pointAcross q.1)| := by
    intro d hd r hr
    obtain ⟨hr₁, hr₂⟩ := abs_lt.1 hr
    rw [lt_abs]
    rcases cornerBase_pointAcross_cases (G := G) hq with ⟨-, hb⟩ | ⟨-, -, hb⟩
    · left; linarith [hb.2, (legPosition_mem (Γ := Γ) G.base d).1]
    · rw [hb]
      rcases le_abs'.1 (hcor q.1 d hq (hd.trans q.2.2.symm)) with h | h
      · left; linarith
      · right; linarith
  rcases i with q' | d
  · obtain ⟨hne, hne'⟩ := hi q' rfl
    rcases Bool.eq_false_or_eq_true q'.1.2.1 with hq' | hq'
    · have ht := abs_le.1 (abs_cornerTilt_mul_le (G := G) q'.1 (z := sheetSign q'.1 / 2)
        (by rcases sheetSign_cases q'.1 with e | e <;> norm_num [e]))
      simp only [topPosition, Sum.elim_inl, slotEnd, hq', if_true, cornerSlot]
      rw [lt_abs]
      rcases le_abs'.1 (cornerBase_pointAcross_separated (G := G) hq hq' hne hne') with h | h
      · right; linarith
      · left; linarith
    · simp only [topPosition, Sum.elim_inl, slotEnd, hq', Bool.false_eq_true, if_false]
      exact hfar q'.1.1 q'.2.2 _ (legSlot_mem hq').2
  · simp only [topPosition, Sum.elim_inr]
    exact hfar d.1 d.2 _ (by simp)

/-- **Above the crossing the two points that a roll joins are neighbours.** -/
theorem eq_of_topPosition_between {p : P} {v : V} {q q' : LoopEnd L p v} (hq : q.1.2.1 = true)
    (hj : q'.1 = joinPoint q.1) {i : StackLabel L p v}
    (hi : G.topPosition i ∈ uIcc (G.topPosition (Sum.inl q : StackLabel L p v))
      (G.topPosition (Sum.inl q' : StackLabel L p v))) : i = Sum.inl q ∨ i = Sum.inl q' := by
  by_contra hne
  rw [not_or] at hne
  have h := cornerBase_separated (G := G) q hq i fun q'' e =>
    ⟨fun h => hne.1 (e.trans (congrArg Sum.inl (Subtype.ext h))),
      fun h => hne.2 (e.trans (congrArg Sum.inl (Subtype.ext (h.trans hj.symm))))⟩
  obtain ⟨-, hjc, hjs⟩ := joinPoint_corner hq
  have ht := fun z hz => abs_le.1 (abs_cornerTilt_mul_le (G := G) q.1 (z := z) hz)
  have hs : ∀ x : Γ.SidePoint L.mid L.corner, |sheetSign x / 2| ≤ 1 / 2 := fun x => by
    rcases sheetSign_cases x with e | e <;> norm_num [e]
  have e : G.topPosition (Sum.inl q : StackLabel L p v) =
      cornerBase (G.pointAcross q.1) + G.cornerTilt L q.1 * (sheetSign q.1 / 2) := by
    simp only [topPosition, Sum.elim_inl, slotEnd, hq, if_true, cornerSlot]
  have e' : G.topPosition (Sum.inl q' : StackLabel L p v) =
      cornerBase (G.pointAcross q.1) + G.cornerTilt L q.1 * (sheetSign (joinPoint q.1) / 2) := by
    simp only [topPosition, Sum.elim_inl]
    rw [hj]
    rw [slotEnd, if_pos hjc, cornerSlot_joinPoint hq, cornerSlot]
  rw [e, e'] at hi
  refine h.not_ge (abs_le.2 ?_)
  rcases mem_uIcc.1 hi with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    constructor <;> linarith [ht _ (hs q.1), ht _ (hs (joinPoint q.1))]

end ThickGraph

end LatticeConjectures.Skein
