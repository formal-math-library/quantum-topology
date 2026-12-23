/-
The sweep of the brick web of a word.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsBrickEvent
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsHeight
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsWord
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsSweepChain
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range

/-!
# The sweep of the brick web of a word

The changes of a word follow each other upwards, each in a row of its own, so the brick web of
the word is swept through the events of its changes in their order.  For the true heights of a
column run these are the events of the run.

## Main definitions

* `GlFoam.ColumnWord.wordEvents`: the events of the changes of a word.

## Main results

* `GlFoam.ColumnWord.exists_hasSweep_wordHeight`: the brick web of a word sweeps through them.
* `GlFoam.ColumnRun.wordEvents_trueWord`: for a run these are its events.
-/

namespace GlFoam

open Function

namespace ColumnWord

open Brick

/-- The events of one change of a column: at its right end and at its left end. -/
noncomputable def changeEvents (g : ℤ → ℤ) (b t : ℤ) : List SliceEvent :=
  (rightCornerEvent g b t).toList ++ (leftCornerEvent g b t).toList

/-- The events of the changes of a word, with the heights read through `f`. -/
noncomputable def wordEvents (f : ℤ → ℤ) : (ℤ → ℤ) → List (ℤ × ℤ) → List SliceEvent
  | _, [] => []
  | h, op :: w =>
    changeEvents (fun i => f (h i)) op.1 (f (step h op op.1)) ++ wordEvents f (step h op) w

/-- Dropping entries without image does not change a list of images. -/
theorem filterMap_filter_of_none {α β : Type*} (f : α → Option β) (q : α → Bool) :
    ∀ l : List α, (∀ a ∈ l, q a = false → f a = none) →
      (l.filter q).filterMap f = l.filterMap f
  | [], _ => rfl
  | a :: l, h => by
    have ih := filterMap_filter_of_none f q l fun b hb => h b (List.mem_cons_of_mem _ hb)
    cases hq : q a
    · simp [hq, h a List.mem_cons_self hq, ih]
    · simp [hq, List.filterMap_cons, ih]

/-- A list of images with all entries none is empty. -/
theorem filterMap_eq_nil_of_none {α β : Type*} (f : α → Option β) (l : List α)
    (h : ∀ a ∈ l, f a = none) : l.filterMap f = [] :=
  List.filterMap_eq_nil_iff.2 h

/-- A sum over pairs of consecutive numbers. -/
theorem flatMap_range_two_mul {β : Type*} (F : ℕ → List β) :
    ∀ n, (List.range (2 * n)).flatMap F =
      (List.range n).flatMap fun k => F (2 * k) ++ F (2 * k + 1)
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_append,
      flatMap_range_two_mul F n]
    simp

/-- The events of a word, change by change. -/
theorem wordEvents_eq_flatMap (f : ℤ → ℤ) :
    ∀ (h : ℤ → ℤ) (w : List (ℤ × ℤ)), wordEvents f h w =
      (List.range w.length).flatMap fun k =>
        changeEvents (fun i => f (endState h (w.take k) i)) (w.getD k (0, 0)).1
          (f (endState h (w.take (k + 1)) (w.getD k (0, 0)).1))
  | h, [] => rfl
  | h, op :: w => by
    rw [wordEvents, wordEvents_eq_flatMap f (step h op) w, List.length_cons, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map]
    simp [endState]

/-- Two states of a word one change apart agree outside the column of the change. -/
theorem endState_take_succ (h : ℤ → ℤ) (w : List (ℤ × ℤ)) {k : ℕ} (hk : k < w.length) {i : ℤ}
    (hi : i ≠ (w.getD k (0, 0)).1) :
    endState h (w.take (k + 1)) i = endState h (w.take k) i := by
  rw [List.getD_eq_getElem _ _ hk] at hi
  rw [List.take_succ_eq_append_getElem hk, endState_append]
  simp [endState, step, hi]

/-- The heights of a row of the brick web of a word. -/
theorem row_wordHeight {f h : ℤ → ℤ} {w : List (ℤ × ℤ)} (hf : ∀ k, f (h k) = 0)
    (hw : endState h w = h) (y i : ℤ) :
    row (wordHeight f h w) y i =
      f (endState h (w.take ((y - i) / 2 + (i + 1) / 2).toNat) i) :=
  wordHeight_apply hf hw _

/-- The brick web of a word is swept, with any small positive tilt, through the events of its
changes. -/
theorem exists_hasSweep_wordHeight {f h : ℤ → ℤ} {w : List (ℤ × ℤ)} (hf : ∀ k, f (h k) = 0)
    (hw : endState h w = h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      (web (wordHeight f h w)).HasSweep ε (wordEvents f h w) := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : ℕ, ∀ op ∈ w, -(W : ℤ) + 1 < op.1 ∧ op.1 + 1 < W := by
    clear hf hw
    induction w with
    | nil => exact ⟨0, by simp⟩
    | cons op w ih =>
      obtain ⟨W, hW⟩ := ih
      refine ⟨max W (op.1.natAbs + 2), fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := hW x hx
        omega
  refine ⟨1 / (2 * W + 1), by positivity, fun ε hε0 hε1 => ?_⟩
  set H := wordHeight f h w with hH
  have hsmall : IsSmallTilt H W ε := by
    refine ⟨hε0, by rwa [lt_div_iff₀ (by positivity)] at hε1, fun p hp => ?_⟩
    have hmem : p ∈ wordSupport w := by
      by_contra hc
      exact hp (Finsupp.indicator_of_notMem hc _)
    obtain ⟨i, hi, hp'⟩ := Finset.mem_biUnion.1 hmem
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp'
    obtain ⟨op, hop, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
    have := hW op hop
    omega
  refine ⟨isSweep_web hsmall, ?_⟩
  set rowPoints : ℕ → List (ℝ × ℝ) :=
    fun y => (List.range (2 * W + 1)).map fun k : ℕ => point ((W : ℤ) - k, (y : ℤ)) with hrp
  set pts := (List.range (2 * w.length)).flatMap rowPoints with hpts
  have hzero : ∀ y : ℤ, y ≤ 0 ∨ 2 * (w.length : ℤ) ≤ y → ∀ i, row H y i = 0 := by
    intro y hy i
    rw [hH, row_wordHeight hf hw]
    rcases hy with hy | hy
    · rw [show ((y - i) / 2 + (i + 1) / 2).toNat = 0 by omega, List.take_zero]
      exact hf _
    · rw [List.take_of_length_le (by omega), hw]
      exact hf _
  refine ⟨pts.filter fun p => decide (p ∈ (web H).points), fun p => ?_, ?_, ?_⟩
  · simp only [List.mem_filter, decide_eq_true_eq]
    refine ⟨And.right, fun hp => ⟨?_, hp⟩⟩
    obtain ⟨⟨x, y⟩, rfl, hx⟩ := exists_point_of_mem_points hsmall hp
    have hy : 0 ≤ y ∧ y < 2 * (w.length : ℤ) := by
      by_contra hc
      have hdeg := (isSweep_web hsmall).card_lowerEnds_add hp
      have hr : ∀ i, row H y i = 0 ∧ row H (y + 1) i = 0 := fun i =>
        ⟨hzero y (by omega) i, hzero (y + 1) (by omega) i⟩
      by_cases hev : 2 ∣ y - x
      · obtain ⟨e1, e2⟩ := card_ends_even hsmall hev
        simp [e1, e2, hr] at hdeg
      · obtain ⟨e1, e2⟩ := card_ends_odd hsmall hev
        simp [e1, e2, hr] at hdeg
    refine List.mem_flatMap.2 ⟨y.toNat, List.mem_range.2 (by omega), ?_⟩
    refine List.mem_map.2 ⟨((W : ℤ) - x).toNat, List.mem_range.2 (by omega), ?_⟩
    exact congrArg point (Prod.ext (by omega) (by omega))
  · refine List.Pairwise.filter _ (List.pairwise_flatMap.2 ⟨fun y _ => ?_, ?_⟩)
    · refine List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun {a b} ha hb hab => ?_)
      rw [List.mem_range] at ha hb
      rw [hsmall.level_lt_iff ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
      exact Or.inr ⟨rfl, by omega⟩
    · refine List.pairwise_lt_range.imp fun {a b} hab p hp q hq => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
      obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hq
      rw [List.mem_range] at hk hk'
      rw [hsmall.level_lt_iff ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
      exact Or.inl (by simpa using hab)
  have hnone : ∀ p, p ∉ (web H).points → (web H).eventAt ε p = none := by
    intro p hp
    have h1 : (web H).lowerEnds ε p = ∅ := Finset.eq_empty_of_forall_notMem fun e he =>
      hp (PlaneWeb.mem_points_iff.2
        ⟨e, (PlaneWeb.mem_lowerEnds.1 he).imp And.left And.left⟩)
    have h2 : (web H).upperEnds ε p = ∅ := Finset.eq_empty_of_forall_notMem fun e he =>
      hp (PlaneWeb.mem_points_iff.2
        ⟨e, (PlaneWeb.mem_upperEnds.1 he).imp And.left And.left⟩)
    simp [PlaneWeb.eventAt, h1, h2]
  rw [filterMap_filter_of_none _ _ _ fun p _ hp => hnone p (by simpa using hp), hpts,
    List.filterMap_flatMap, flatMap_range_two_mul, wordEvents_eq_flatMap]
  refine List.flatMap_congr fun k hk => ?_
  rw [List.mem_range] at hk
  set b := (w.getD k (0, 0)).1 with hbdef
  have hb : -(W : ℤ) + 1 < b ∧ b + 1 < W :=
    hW _ (List.getD_eq_getElem w (0, 0) hk ▸ List.getElem_mem hk)
  set g := fun i => f (endState h (w.take k) i) with hg
  set g' := fun i => f (endState h (w.take (k + 1)) i) with hg'
  have hgg : ∀ i, i ≠ b → g' i = g i := fun i hi => congrArg f (endState_take_succ h w hk hi)
  have r0 : row H (2 * k : ℕ) = g := funext fun i => by
    rw [hH, row_wordHeight hf hw,
      show (((2 * k : ℕ) : ℤ) - i) / 2 + (i + 1) / 2 = (k : ℤ) by omega, Int.toNat_natCast]
  have r2 : row H ((2 * k + 1 : ℕ) + 1 : ℤ) = g' := funext fun i => by
    rw [hH, row_wordHeight hf hw,
      show ((((2 * k + 1 : ℕ) : ℤ) + 1) - i) / 2 + (i + 1) / 2 = ((k + 1 : ℕ) : ℤ) by omega,
      Int.toNat_natCast]
  have r1 : row H (2 * k + 1 : ℕ) = if 2 ∣ b then g else g' := funext fun i => by
    rw [hH, row_wordHeight hf hw]
    rcases eq_or_ne i b with rfl | hi
    · split_ifs with hpar
      · rw [show ((((2 * k + 1 : ℕ) : ℤ)) - b) / 2 + (b + 1) / 2 = (k : ℤ) by omega,
          Int.toNat_natCast]
      · rw [show ((((2 * k + 1 : ℕ) : ℤ)) - b) / 2 + (b + 1) / 2 = ((k + 1 : ℕ) : ℤ) by omega,
          Int.toNat_natCast]
    · have e := hgg i hi
      by_cases hpar : 2 ∣ i
      · rw [show ((((2 * k + 1 : ℕ) : ℤ)) - i) / 2 + (i + 1) / 2 = (k : ℤ) by omega,
          Int.toNat_natCast]
        split_ifs
        · rfl
        · exact e.symm
      · rw [show ((((2 * k + 1 : ℕ) : ℤ)) - i) / 2 + (i + 1) / 2 = ((k + 1 : ℕ) : ℤ) by omega,
          Int.toNat_natCast]
        split_ifs
        · exact e
        · rfl
  have hsame : ∀ y : ℕ, row H ((y : ℤ) + 1) = row H y →
      (rowPoints y).filterMap ((web H).eventAt ε) = [] := by
    intro y hr
    refine filterMap_eq_nil_of_none _ _ fun p hp => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    rw [List.mem_range] at hi
    by_cases hev : 2 ∣ (y : ℤ) - ((W : ℤ) - i)
    · rw [eventAt_even hsmall ⟨by omega, by omega⟩ hev, hr]
      simp [rightCornerEvent]
    · rw [eventAt_odd hsmall ⟨by omega, by omega⟩ hev, hr]
      simp [leftCornerEvent]
  have hchange : ∀ y : ℕ, ¬2 ∣ (y : ℤ) - b → row H y = g → row H ((y : ℤ) + 1) = g' →
      (rowPoints y).filterMap ((web H).eventAt ε) = changeEvents g b (g' b) := by
    intro y hpar hr hr'
    have hev : ∀ i : ℕ, i < 2 * W + 1 → (W : ℤ) - i ≠ b + 1 → (W : ℤ) - i ≠ b →
        (web H).eventAt ε (point ((W : ℤ) - i, (y : ℤ))) = none := by
      intro i hi h1 h2
      by_cases hev : 2 ∣ (y : ℤ) - ((W : ℤ) - i)
      · rw [eventAt_even hsmall ⟨by omega, by omega⟩ hev, hr, hr', hgg _ (by omega)]
        simp [rightCornerEvent]
      · rw [eventAt_odd hsmall ⟨by omega, by omega⟩ hev, hr, hr', hgg _ (by omega)]
        simp [leftCornerEvent]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (W : ℤ) - m = b + 1 := ⟨((W : ℤ) - b - 1).toNat, by omega⟩
    obtain ⟨r, hr2⟩ : ∃ r : ℕ, 2 * W + 1 = m + (2 + r) := ⟨2 * W + 1 - m - 2, by omega⟩
    rw [hrp]
    simp only [hr2, List.range_add, List.map_append, List.filterMap_append, List.map_map]
    rw [filterMap_eq_nil_of_none _ _ fun p hp => ?_]
    · rw [List.nil_append, filterMap_eq_nil_of_none _ ((List.range r).map _) fun p hp => ?_]
      · rw [List.append_nil]
        have h1 : (web H).eventAt ε (point (b + 1, (y : ℤ))) = rightCornerEvent g b (g' b) := by
          rw [eventAt_even hsmall ⟨by omega, by omega⟩ (by omega), hr, hr', add_sub_cancel_right]
        have h2 : (web H).eventAt ε (point (b, (y : ℤ))) = leftCornerEvent g b (g' b) := by
          rw [eventAt_odd hsmall ⟨by omega, by omega⟩ (by omega), hr, hr']
        simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
          List.map_cons, List.map_nil, Function.comp_apply, Nat.add_zero, hm,
          show (W : ℤ) - ((m + 1 : ℕ) : ℤ) = b by omega]
        rw [List.filterMap_cons, List.filterMap_cons, List.filterMap_nil, h1, h2, changeEvents]
        cases rightCornerEvent g b (g' b) <;> cases leftCornerEvent g b (g' b) <;> rfl
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
        rw [List.mem_range] at hi
        simp only [Function.comp_apply]
        exact hev _ (by omega) (by omega) (by omega)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
      rw [List.mem_range] at hi
      exact hev _ (by omega) (by omega) (by omega)
  by_cases hpar : 2 ∣ b
  · rw [hsame (2 * k) ?_, hchange (2 * k + 1) (by omega) ?_ r2, List.nil_append]
    · rw [r1, if_pos hpar]
    · rw [show ((2 * k : ℕ) : ℤ) + 1 = ((2 * k + 1 : ℕ) : ℤ) by omega, r1, r0, if_pos hpar]
  · rw [hchange (2 * k) (by omega) r0 ?_, hsame (2 * k + 1) ?_, List.append_nil]
    · rw [r2, r1, if_neg hpar]
    · rw [show ((2 * k : ℕ) : ℤ) + 1 = ((2 * k + 1 : ℕ) : ℤ) by omega, r1, if_neg hpar]

end ColumnWord

namespace ColumnRun

variable {N : ℕ} {U T U' T' : ℤ → ℤ} {ops : List (ℤ × ℤ × ℤ)} {es : List SliceEvent}

open ColumnWord in
/-- A change of a run makes, as a change of the brick web, the event of the run. -/
theorem changeEvents_eq {b t : ℤ} (h : ColumnChange N T b t) :
    changeEvents T b t = (columnEvent T b t).toList := by
  have hs : T (b - 1) = T b → strandsLeft T (b + 1) = strandsLeft T b := fun he => by
    unfold strandsLeft
    congr 1
    ext c
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hc
      exact h2 (by rw [show c = b - 1 by omega, sub_add_cancel, he])
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
  obtain ⟨-, ⟨hl, ht⟩ | ⟨hl, hr, ht⟩⟩ := h
  · rw [changeEvents, Brick.leftCornerEvent, if_pos (Or.inl hl), Brick.rightCornerEvent,
      columnEvent, if_pos hl, hs hl, Option.toList_none, List.append_nil]
    rcases ht with ht | ht
    · rw [if_pos (Or.inr ht), if_pos ht]
    · by_cases h2 : t = T (b + 1)
      · rw [if_pos (Or.inr h2), if_pos h2]
      · rw [if_neg (not_or.2 ⟨Ne.symm ht, h2⟩), if_neg h2]
  · rw [changeEvents, Brick.rightCornerEvent, if_pos (Or.inr ht), Brick.leftCornerEvent,
      columnEvent, if_neg (not_or.2 ⟨hl, by rw [ht]; exact hr⟩), if_neg hl, ht,
      Option.toList_none, List.nil_append]

/-- The brick web of the true heights of a run has the events of the run. -/
theorem wordEvents_trueWord (h : ColumnRun N U T ops U' T' es) :
    ColumnWord.wordEvents id T (trueWord T ops) = es := by
  induction h with
  | nil _ => rfl
  | @cons U T U' T' b t u ops es _ hc _ ih =>
    rw [trueWord, ColumnWord.wordEvents, ColumnWord.step_eq_update, ih]
    simp [changeEvents_eq hc]

end ColumnRun

end GlFoam
