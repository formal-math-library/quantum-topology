/-
The numbers of maxima and minima of a component of a q-tangle diagram.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.DeltaCuts
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Exists

/-!
# The extrema of a component

Across a level the number of points at which a component runs upwards grows by one at each of its
maxima and falls by one at each of its minima. On the top line such a point is the last one of an
arc, on the bottom line the first one. So the numbers of minima and maxima of a component differ
by what its ends give.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.numMinima_add_eq`.
-/

open Kontsevich Diagram

noncomputable section

namespace FiniteTypeFoundations.QTangleDecomposition

variable {X : Type} (D : QTangleDecomposition X) (x : X)

/-- The numbers of the points of the cut `j` at which the component `x` runs upwards. -/
def upPoints (j : ℕ) : Finset ℕ :=
  (Finset.range ((QTangle.dirs D.top D.levels).getD j []).length).filter fun p =>
    (j, p) ∈ D.walk x ∧ D.isUp (j, p) = true

variable {D x}

theorem mem_upPoints {j p : ℕ} :
    p ∈ D.upPoints x j ↔ (j, p) ∈ D.walk x ∧ D.isUp (j, p) = true := by
  rw [upPoints, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  exact fun h => (QTangle.mem_points.1 ((D.walk_nodup x).2 _ h.1)).2

/-- The strands that run through a level keep their component and direction. -/
theorem card_filter_upPoints {j : ℕ} (hj : j < D.levels.length)
    [DecidablePred D.levels[j].shape.IsCupEnd] [DecidablePred D.levels[j].shape.IsCapEnd] :
    ((D.upPoints x j).filter fun p => ¬D.levels[j].shape.IsCupEnd p).card =
      ((D.upPoints x (j + 1)).filter fun q => ¬D.levels[j].shape.IsCapEnd q).card := by
  have hm : ∀ {p}, p ∈ D.upPoints x j → p < D.levels[j].shape.above.length := fun h =>
    (mem_cut_above hj).1 ((D.walk_nodup x).2 _ (mem_upPoints.1 h).1)
  have hthru : ∀ {p}, p < D.levels[j].shape.above.length → ¬D.levels[j].shape.IsCupEnd p →
      (D.levels[j].shape.thru p ∈ D.upPoints x (j + 1) ↔ p ∈ D.upPoints x j) := fun h hne => by
    rw [mem_upPoints, mem_upPoints, isUp_thru hj h hne, ← compAt_eq_some_iff, ← compAt_eq_some_iff,
      compAt_thru hj h hne]
  refine Finset.card_bij (fun p _ => D.levels[j].shape.thru p) (fun p hp => ?_)
    (fun p hp q hq he => ?_) (fun q hq => ?_)
  · rw [Finset.mem_filter] at hp ⊢
    exact ⟨(hthru (hm hp.1) hp.2).2 hp.1, (Level.Shape.simpleThrough_row (hm hp.1) hp.2).2.2⟩
  · rw [Finset.mem_filter] at hp hq
    have key : ∀ {p}, p < D.levels[j].shape.above.length → ¬D.levels[j].shape.IsCupEnd p →
        simpleThrough D.levels[j].shape.row (false, D.levels[j].shape.thru p) = (true, p) :=
      fun {p} h hne => by
        have := simpleThrough_simpleThrough_of_lt (s := D.levels[j].shape.row) (x := (true, p))
          (by rw [Level.Shape.simpleEnds_row.1]; exact h)
        rwa [(Level.Shape.simpleThrough_row h hne).1] at this
    exact congrArg Prod.snd (((key (hm hp.1) hp.2).symm.trans (by rw [he])).trans
      (key (hm hq.1) hq.2))
  · rw [Finset.mem_filter] at hq
    obtain ⟨p, hp, hne, rfl⟩ := Level.Shape.exists_thru_eq
      ((mem_cut_below hj).1 ((D.walk_nodup x).2 _ (mem_upPoints.1 hq.1).1)) hq.2
    exact ⟨p, Finset.mem_filter.2 ⟨(hthru hp hne).1 hq.1, hne⟩, rfl⟩

/-- Of the two ends of an extremum one runs upwards. -/
theorem card_filter_ends {j i : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ p, P p ↔ p = i ∨ p = i + 1) (hw : (j, i + 1) ∈ D.walk x ↔ (j, i) ∈ D.walk x)
    (hu : D.isUp (j, i + 1) = !D.isUp (j, i)) :
    ((D.upPoints x j).filter P).card = if (j, i) ∈ D.walk x then 1 else 0 := by
  rw [Finset.filter_congr fun p _ => hP p]
  split_ifs with hi
  · rw [Finset.card_eq_one]
    refine ⟨if D.isUp (j, i) then i else i + 1, Finset.ext fun p => ?_⟩
    rw [Finset.mem_filter, mem_upPoints, Finset.mem_singleton]
    cases hd : D.isUp (j, i) <;> rw [hd] at hu
    · refine ⟨?_, ?_⟩
      · rintro ⟨⟨-, hp⟩, rfl | rfl⟩
        · simp [hd] at hp
        · rfl
      · rintro rfl
        exact ⟨⟨hw.2 hi, hu⟩, Or.inr rfl⟩
    · refine ⟨?_, ?_⟩
      · rintro ⟨⟨-, hp⟩, rfl | rfl⟩
        · rfl
        · simp [hu] at hp
      · rintro rfl
        exact ⟨⟨hi, hd⟩, Or.inl rfl⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro p hp (rfl | rfl)
    · exact hi (mem_upPoints.1 hp).1
    · exact hi (hw.1 (mem_upPoints.1 hp).1)

variable (D x) in
/-- Whether the component `x` has its minimum at the level `j`. -/
def hasCupAt (j : ℕ) : Bool :=
  match (D.levels[j]?).map Level.shape with
  | some (.cup _ i) => decide ((j, i) ∈ D.walk x)
  | _ => false

variable (D x) in
/-- Whether the component `x` has its maximum at the level `j`. -/
def hasCapAt (j : ℕ) : Bool :=
  match (D.levels[j]?).map Level.shape with
  | some (.cap _ i) => decide ((j + 1, i) ∈ D.walk x)
  | _ => false

/-- **Across a level the rising points of a component grow by its maximum and fall by its
minimum.** -/
theorem card_upPoints_succ {j : ℕ} (hj : j < D.levels.length) :
    (D.upPoints x (j + 1)).card + (if D.hasCupAt x j then 1 else 0) =
      (D.upPoints x j).card + if D.hasCapAt x j then 1 else 0 := by
  classical
  have h := card_filter_upPoints (x := x) hj
  have ha := Finset.card_filter_add_card_filter_not (s := D.upPoints x j)
    fun p => D.levels[j].shape.IsCupEnd p
  have hb := Finset.card_filter_add_card_filter_not (s := D.upPoints x (j + 1))
    fun q => D.levels[j].shape.IsCapEnd q
  have hdir := Level.Shape.dirs_of_orientedRow D.levels[j].oriented
  have hcup : ((D.upPoints x j).filter fun p => D.levels[j].shape.IsCupEnd p).card =
      if D.hasCupAt x j then 1 else 0 := by
    unfold hasCupAt
    rw [List.getElem?_eq_getElem hj, Option.map_some]
    cases hs : D.levels[j].shape with
    | @cup t i hi =>
      have hend := D.compAt_exitPoint hj (e := (true, i))
        (by rw [Level.Shape.simpleEnds_row.1, hs, (Level.Shape.width_cup t i hi).1]; omega)
      rw [hs, (Level.Shape.simpleThrough_row_cup t i).1] at hend
      change _ = if decide ((j, i) ∈ D.walk x) = true then 1 else 0
      rw [card_filter_ends (P := (Level.Shape.cup t i).IsCupEnd) fun _ => Iff.rfl]
      · simp only [decide_eq_true_eq]
      · rw [← compAt_eq_some_iff, ← compAt_eq_some_iff]
        exact iff_of_eq (congrArg (· = some x) hend)
      · simp only [isUp, QTangle.isUp, QTangle.getD_dirs_top D.joins hj]
        exact hdir.2.2.2.2 t i hi hs
    | cap t i => exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ => id)
    | crossing b t i => exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ => id)
    | move r t i A B C => exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ => id)
  have hcap : ((D.upPoints x (j + 1)).filter fun q => D.levels[j].shape.IsCapEnd q).card =
      if D.hasCapAt x j then 1 else 0 := by
    unfold hasCapAt
    rw [List.getElem?_eq_getElem hj, Option.map_some]
    cases hs : D.levels[j].shape with
    | @cap t i hi =>
      have hend := D.compAt_exitPoint hj (e := (false, i))
        (by rw [Level.Shape.simpleEnds_row.2, hs, (Level.Shape.width_cap t i hi).2]; omega)
      rw [hs, (Level.Shape.simpleThrough_row_cap t i).1] at hend
      change _ = if decide ((j + 1, i) ∈ D.walk x) = true then 1 else 0
      rw [card_filter_ends (P := (Level.Shape.cap t i).IsCapEnd) fun _ => Iff.rfl]
      · simp only [decide_eq_true_eq]
      · rw [← compAt_eq_some_iff, ← compAt_eq_some_iff]
        exact iff_of_eq (congrArg (· = some x) hend)
      · simp only [isUp, QTangle.isUp, QTangle.getD_dirs_bottom hj]
        exact hdir.2.2.2.1 t i hi hs
    | cup t i => exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ => id)
    | crossing b t i => exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ => id)
    | move r t i A B C => exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ => id)
  omega

theorem card_upPoints {j : ℕ} (hj : j ≤ D.levels.length) :
    (D.upPoints x j).card + (List.range j).countP (D.hasCupAt x) =
      (D.upPoints x 0).card + (List.range j).countP (D.hasCapAt x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := card_upPoints_succ (x := x) hj
    have := ih (Nat.le_of_succ_le hj)
    rw [List.range_succ, List.countP_append, List.countP_append, List.countP_singleton,
      List.countP_singleton]
    omega

theorem numMinima_eq_countP_hasCupAt :
    D.numMinima x = (List.range D.levels.length).countP (D.hasCupAt x) := by
  rw [numMinima, ← List.map_coe_finRange_eq_range, List.countP_map]
  refine List.countP_congr fun j _ => ?_
  rw [Function.comp_apply, hasCupAt, List.getElem?_eq_getElem j.isLt, Option.map_some]
  cases D.levels[j].shape <;> rfl

theorem numMaxima_eq_countP_hasCapAt :
    D.numMaxima x = (List.range D.levels.length).countP (D.hasCapAt x) := by
  rw [numMaxima, ← List.map_coe_finRange_eq_range, List.countP_map]
  refine List.countP_congr fun j _ => ?_
  rw [Function.comp_apply, hasCapAt, List.getElem?_eq_getElem j.isLt, Option.map_some]
  cases D.levels[j].shape <;> rfl

/-- On the top line a component runs upwards only where it leaves the picture. -/
theorem card_upPoints_zero (D : QTangleDecomposition X) (x : X) :
    (D.upPoints x 0).card =
      if D.closed x = false ∧ (D.exitPlace x).1 = true then 1 else 0 := by
  split_ifs with h
  · obtain ⟨hc, hu⟩ := h
    refine Finset.card_eq_one.2 ⟨(D.exitPlace x).2, Finset.ext fun p => ?_⟩
    rw [mem_upPoints, Finset.mem_singleton]
    refine ⟨fun hp => ?_, ?_⟩
    · have := (D.top_mem_walk hp.1).2
      rw [if_pos hp.2] at this
      rw [exitPlace, this]
    · rintro rfl
      have hl := ((map_eq_tail_iff (D.walk_ne_nil x)).1 (D.walk_arc x hc).2).2
      rw [getLastD_eq_getLast (D.walk_ne_nil x)] at hl
      have h0 : ((D.walk x).getLastD (0, 0)).1 = 0 := by
        by_contra hne
        rw [QTangle.next?,
          if_pos (show QTangle.isUp D.top D.levels ((D.walk x).getLastD (0, 0)) = true from hu),
          if_neg hne] at hl
        exact Option.some_ne_none _ hl
      have he : (0, (D.exitPlace x).2) = (D.walk x).getLastD (0, 0) := Prod.ext h0.symm rfl
      rw [he]
      exact ⟨getLastD_eq_getLast (D.walk_ne_nil x) ▸ List.getLast_mem _, hu⟩
  · refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun p hp => h ?_)
    rw [mem_upPoints] at hp
    obtain ⟨hc, hl⟩ := D.top_mem_walk hp.1
    rw [if_pos hp.2] at hl
    exact ⟨hc, by rw [exitPlace, hl]; exact hp.2⟩

/-- On the bottom line a component runs upwards only where it enters the picture. -/
theorem card_upPoints_length (D : QTangleDecomposition X) (x : X) :
    (D.upPoints x D.levels.length).card =
      if D.closed x = false ∧ (D.entryPlace x).1 = false then 1 else 0 := by
  split_ifs with h
  · obtain ⟨hc, hu⟩ := h
    have hu' : D.isUp ((D.walk x).headD (0, 0)) = true := by rw [isUp_head, hu]; rfl
    refine Finset.card_eq_one.2 ⟨(D.entryPlace x).2, Finset.ext fun p => ?_⟩
    rw [mem_upPoints, Finset.mem_singleton]
    refine ⟨fun hp => ?_, ?_⟩
    · have := (D.bottom_mem_walk hp.1).2
      rw [if_pos hp.2] at this
      rw [entryPlace, this]
    · rintro rfl
      have he := (D.walk_arc x hc).1
      have h0 : ((D.walk x).headD (0, 0)).1 = D.levels.length := by
        unfold QTangle.enters at he
        rw [show QTangle.isUp D.top D.levels ((D.walk x).headD (0, 0)) = true from hu'] at he
        simpa using he
      have he : (D.levels.length, (D.entryPlace x).2) = (D.walk x).headD (0, 0) :=
        Prod.ext h0.symm rfl
      rw [he]
      exact ⟨headD_eq_head (D.walk_ne_nil x) ▸ List.head_mem _, hu'⟩
  · refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun p hp => h ?_)
    rw [mem_upPoints] at hp
    obtain ⟨hc, hl⟩ := D.bottom_mem_walk hp.1
    rw [if_pos hp.2] at hl
    exact ⟨hc, by rw [entryPlace, hl, hp.2]; rfl⟩

/-- **The ends of a component give the difference of its numbers of minima and maxima.** -/
theorem numMinima_add_eq (D : QTangleDecomposition X) (x : X) :
    D.numMinima x + (if D.closed x = false ∧ (D.entryPlace x).1 = false then 1 else 0) =
      D.numMaxima x + if D.closed x = false ∧ (D.exitPlace x).1 = true then 1 else 0 := by
  have h := card_upPoints (D := D) (x := x) le_rfl
  rw [card_upPoints_zero, card_upPoints_length, ← numMinima_eq_countP_hasCupAt,
    ← numMaxima_eq_countP_hasCapAt] at h
  omega

end FiniteTypeFoundations.QTangleDecomposition

end
