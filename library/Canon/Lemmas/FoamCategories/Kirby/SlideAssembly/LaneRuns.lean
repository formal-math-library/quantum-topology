/-
Runs of segments in a layered diagram, and the places of parallels.
-/
import Canon.Lemmas.FoamCategories.Kirby.CrossingParity

/-!
# Runs of segments and lanes

A run is a chain of segments of one name from one point to another.  The parallels that replace
the strands of a word are its lanes, counted from the left as seen along the strand.

## Main definitions

* `FoamCat.IsSegmentRun`: a chain of segments of a name, with its two ends.
* `FoamCat.Joins`: a run in one of the two directions.
* `FoamCat.laneIndex`, `FoamCat.flatPlace`, `FoamCat.lanePlace`: the places of lanes.
* `FoamCat.shiftSegment`: a segment moved.

## Main results

* `FoamCat.Joins.append`: runs one after the other.
* `FoamCat.Joins.isCycle`: a closed run is a cycle.
* `FoamCat.layerSegments_whisker`: the segments of a whiskered layer.
-/

open Diagram.Layered

namespace FoamCat

variable {r : ℕ}

/-- The segments `path` are a chain of segments named `c` from the point `A` to the point `B`. -/
inductive IsSegmentRun (ls : List (TangleLayer r)) (c : Option (Fin r)) :
    List (ℕ × ℕ) → ℕ × ℕ → ℕ × ℕ → Prop
  | single {s : ℕ × ℕ} {σ : Segment r} : segmentAt ls s = some σ → σ.strand.1 = c →
      IsSegmentRun ls c [s] σ.tail σ.head
  | cons {s : ℕ × ℕ} {σ : Segment r} {path : List (ℕ × ℕ)} {B : ℕ × ℕ} :
      segmentAt ls s = some σ → σ.strand.1 = c → IsSegmentRun ls c path σ.head B →
      IsSegmentRun ls c (s :: path) σ.tail B

namespace IsSegmentRun

variable {ls ls' : List (TangleLayer r)} {c : Option (Fin r)} {path q : List (ℕ × ℕ)}
  {A B C : ℕ × ℕ}

theorem ne_nil (h : IsSegmentRun ls c path A B) : path ≠ [] := by cases h <;> simp

theorem append (h : IsSegmentRun ls c path A B) (h' : IsSegmentRun ls c q B C) :
    IsSegmentRun ls c (path ++ q) A C := by
  induction h with
  | single hs hc => exact .cons hs hc h'
  | cons hs hc _ ih => exact .cons hs hc (ih h')

theorem exists_segmentAt (h : IsSegmentRun ls c path A B) {s : ℕ × ℕ} (hs : s ∈ path) :
    ∃ σ, segmentAt ls s = some σ ∧ σ.strand.1 = c := by
  induction h with
  | single h₁ h₂ => exact ⟨_, List.mem_singleton.1 hs ▸ h₁, h₂⟩
  | cons h₁ h₂ _ ih =>
    rcases List.mem_cons.1 hs with rfl | hs
    exacts [⟨_, h₁, h₂⟩, ih hs]

/-- The first segment of a run begins at its first point. -/
theorem exists_head (h : IsSegmentRun ls c path A B) :
    ∃ s q σ, path = s :: q ∧ segmentAt ls s = some σ ∧ σ.tail = A := by
  cases h with
  | single h₁ _ => exact ⟨_, [], _, rfl, h₁, rfl⟩
  | cons h₁ _ _ => exact ⟨_, _, _, rfl, h₁, rfl⟩

/-- The last segment of a run ends at its last point. -/
theorem exists_last (h : IsSegmentRun ls c path A B) :
    ∃ s q σ, path = q ++ [s] ∧ segmentAt ls s = some σ ∧ σ.head = B := by
  induction h with
  | single h₁ _ => exact ⟨_, [], _, rfl, h₁, rfl⟩
  | cons _ _ _ ih =>
    obtain ⟨s, q, σ, rfl, h, e⟩ := ih
    exact ⟨s, _ :: q, σ, rfl, h, e⟩

/-- The segments of a run follow one another. -/
theorem isChain (h : IsSegmentRun ls c path A B) : List.IsChain (Follows ls) path := by
  induction h with
  | single => exact .singleton _
  | cons h₁ _ h₂ ih =>
    obtain ⟨s', q, τ, rfl, h₃, e⟩ := h₂.exists_head
    exact List.IsChain.cons_cons ⟨_, τ, h₁, h₃, e.symm⟩ ih

/-- A closed run without repetition is a cycle. -/
theorem isCycle (h : IsSegmentRun ls c path A A) (hn : path.Nodup) : IsCycle ls c path := by
  refine ⟨h.ne_nil, hn, fun s hs => h.exists_segmentAt hs, ?_⟩
  obtain ⟨s, q, σ, e, hs, rfl⟩ := h.exists_head
  subst e
  have hs' := h.exists_segmentAt List.mem_cons_self
  obtain ⟨σ', hσ', hc⟩ := hs'
  exact (h.append (.single hs (Option.some_injective _ (hs.symm.trans hσ') ▸ hc))).isChain

/-- A run read in another diagram. -/
theorem map (h : IsSegmentRun ls c path A B) {f : ℕ × ℕ → ℕ × ℕ} {g : ℕ × ℕ → ℕ × ℕ}
    (hfg : ∀ s σ, segmentAt ls s = some σ → segmentAt ls' (f s) = some ⟨σ.1, g σ.tail, g σ.head⟩) :
    IsSegmentRun ls' c (path.map f) (g A) (g B) := by
  induction h with
  | single h₁ h₂ => exact .single (hfg _ _ h₁) h₂
  | cons h₁ h₂ _ ih => exact .cons (hfg _ _ h₁) h₂ ih

end IsSegmentRun

/-- The segments `path` join `A` to `B`: a run from `A` to `B` if `d` holds, and otherwise, read
backwards, a run from `B` to `A`. -/
def Joins (ls : List (TangleLayer r)) (c : Option (Fin r)) (d : Bool) (path : List (ℕ × ℕ))
    (A B : ℕ × ℕ) : Prop :=
  if d then IsSegmentRun ls c path A B else IsSegmentRun ls c path.reverse B A

namespace Joins

variable {ls ls' : List (TangleLayer r)} {c : Option (Fin r)} {d : Bool} {path q : List (ℕ × ℕ)}
  {A B C : ℕ × ℕ}

theorem reverse (h : Joins ls c d path A B) : Joins ls c (!d) path.reverse B A := by
  cases d <;> simpa [Joins] using h

theorem append (h : Joins ls c d path A B) (h' : Joins ls c d q B C) :
    Joins ls c d (path ++ q) A C := by
  cases d
  · simp only [Joins, Bool.false_eq_true, if_false, List.reverse_append] at *
    exact h'.append h
  · simp only [Joins, if_true] at *
    exact h.append h'

theorem ne_nil (h : Joins ls c d path A B) : path ≠ [] := by
  cases d
  · exact fun e => (show IsSegmentRun ls c path.reverse B A from h).ne_nil (by simp [e])
  · exact (show IsSegmentRun ls c path A B from h).ne_nil

theorem exists_segmentAt (h : Joins ls c d path A B) {s : ℕ × ℕ} (hs : s ∈ path) :
    ∃ σ, segmentAt ls s = some σ ∧ σ.strand.1 = c := by
  cases d
  · exact IsSegmentRun.exists_segmentAt (by simpa [Joins] using h) (List.mem_reverse.2 hs)
  · exact IsSegmentRun.exists_segmentAt (by simpa [Joins] using h) hs

/-- One segment drawn upwards joins its lower point to its upper one. -/
theorem ofUpward {s : ℕ × ℕ} {x : TangleStrand r}
    (h : segmentAt ls s = some (Segment.ofUpward x A B)) : Joins ls x.1 x.2 [s] A B := by
  obtain ⟨a, b⟩ := x
  cases b <;> simpa [Joins, Segment.ofUpward] using IsSegmentRun.single h rfl

/-- One segment drawn upwards joins its upper point to its lower one. -/
theorem ofUpward' {s : ℕ × ℕ} {x : TangleStrand r}
    (h : segmentAt ls s = some (Segment.ofUpward x A B)) : Joins ls x.1 (!x.2) [s] B A :=
  (ofUpward h).reverse

theorem map (h : Joins ls c d path A B) {f : ℕ × ℕ → ℕ × ℕ} {g : ℕ × ℕ → ℕ × ℕ}
    (hfg : ∀ s σ, segmentAt ls s = some σ → segmentAt ls' (f s) = some ⟨σ.1, g σ.tail, g σ.head⟩) :
    Joins ls' c d (path.map f) (g A) (g B) := by
  cases d
  · simp only [Joins, Bool.false_eq_true, if_false, ← List.map_reverse] at *
    exact IsSegmentRun.map h hfg
  · simp only [Joins, if_true] at *
    exact IsSegmentRun.map h hfg

/-- A closed join without repetition is a cycle, read in the direction of its strands. -/
theorem isCycle (h : Joins ls c d path A A) (hn : path.Nodup) :
    IsCycle ls c (if d then path else path.reverse) := by
  cases d
  · exact IsSegmentRun.isCycle (A := A) (by simpa [Joins] using h) (List.nodup_reverse.2 hn)
  · exact IsSegmentRun.isCycle (A := A) (by simpa [Joins] using h) hn

end Joins

/-- The place, among `μ` parallels counted from the left, of the `a`-th as seen along a strand
that runs upwards if `d` holds. -/
def laneIndex (μ : ℕ) (d : Bool) (a : ℕ) : ℕ := if d then a else μ - 1 - a

theorem laneIndex_lt {μ a : ℕ} (d : Bool) (h : a < μ) : laneIndex μ d a < μ := by
  unfold laneIndex; split <;> omega

theorem laneIndex_laneIndex {μ a : ℕ} (d : Bool) (h : a < μ) :
    laneIndex μ d (laneIndex μ d a) = a := by
  unfold laneIndex; split <;> omega

variable (D : TangleStrand r → List (TangleStrand r))

/-- The place, in the word whose letters are replaced by `D`, of the strand number `a` of those
replacing the letter number `t`. -/
def flatPlace (w : List (TangleStrand r)) (t a : ℕ) : ℕ :=
  ((w.take t).map fun x => (D x).length).sum + a

/-- The place of the lane `a` of the letter number `t`, counted along the direction of the
letter. -/
def lanePlace (w : List (TangleStrand r)) (t a : ℕ) : ℕ :=
  (w[t]?).elim 0 fun x => flatPlace D w t (laneIndex (D x).length x.2 a)

variable {D}

theorem flatPlace_append_left {v w : List (TangleStrand r)} {t : ℕ} (h : t ≤ v.length) (a : ℕ) :
    flatPlace D (v ++ w) t a = flatPlace D v t a := by
  simp [flatPlace, List.take_append, Nat.sub_eq_zero_of_le h]

theorem flatPlace_append_right (v w : List (TangleStrand r)) (i a : ℕ) :
    flatPlace D (v ++ w) (v.length + i) a = (v.flatMap D).length + flatPlace D w i a := by
  simp [flatPlace, List.take_append, List.length_flatMap, Nat.add_assoc, List.take_of_length_le]

theorem lanePlace_append_left {v w : List (TangleStrand r)} {t : ℕ} (h : t < v.length) (a : ℕ) :
    lanePlace D (v ++ w) t a = lanePlace D v t a := by
  simp [lanePlace, List.getElem?_append, h, flatPlace_append_left h.le]

theorem lanePlace_append_right {v w : List (TangleStrand r)} {i : ℕ} (h : i < w.length) (a : ℕ) :
    lanePlace D (v ++ w) (v.length + i) a = (v.flatMap D).length + lanePlace D w i a := by
  simp [lanePlace, h, flatPlace_append_right]

theorem lanePlace_eq {w : List (TangleStrand r)} {t : ℕ} {x : TangleStrand r}
    (h : w[t]? = some x) (a : ℕ) :
    lanePlace D w t a = flatPlace D w t (laneIndex (D x).length x.2 a) := by
  simp [lanePlace, h]

theorem flatPlace_succ (x : TangleStrand r) (w : List (TangleStrand r)) (t a : ℕ) :
    flatPlace D (x :: w) (t + 1) a = (D x).length + flatPlace D w t a := by
  simp [flatPlace, Nat.add_assoc]

/-- The strand at a flat place. -/
theorem getElem?_flatMap_flatPlace {w : List (TangleStrand r)} {t a : ℕ} {x : TangleStrand r}
    (h : w[t]? = some x) (ha : a < (D x).length) :
    (w.flatMap D)[flatPlace D w t a]? = (D x)[a]? := by
  induction w generalizing t with
  | nil => simp at h
  | cons y w ih =>
    cases t with
    | zero =>
      obtain rfl : y = x := by simpa using h
      simp [flatPlace, List.getElem?_append, ha]
    | succ t =>
      rw [flatPlace_succ, List.flatMap_cons, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left, ih (by simpa using h)]

/-- The flat places, letter by letter, count the strands. -/
theorem flatMap_flatPlace : ∀ w : List (TangleStrand r),
    ((List.range w.length).flatMap fun t =>
      (List.range ((w[t]?).elim 0 fun x => (D x).length)).map (flatPlace D w t)) =
      List.range (w.flatMap D).length
  | [] => rfl
  | x :: w => by
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.flatMap_cons, List.length_append, List.range_add]
    congr 1
    · exact List.ext_getElem (by simp) (by simp [flatPlace])
    · rw [← flatMap_flatPlace w, List.map_flatMap]
      refine List.flatMap_congr fun t _ => ?_
      simp [List.map_map, Function.comp_def, flatPlace_succ]

/-- A segment moved `b` levels up and `c` places to the right. -/
def shiftSegment (b c : ℕ) (σ : Segment r) : Segment r :=
  ⟨σ.1, (b + σ.tail.1, c + σ.tail.2), (b + σ.head.1, c + σ.head.2)⟩

theorem shiftSegment_ofUpward (b c : ℕ) (x : TangleStrand r) (A B : ℕ × ℕ) :
    shiftSegment b c (Segment.ofUpward x A B) =
      Segment.ofUpward x (b + A.1, c + A.2) (b + B.1, c + B.2) := by
  unfold Segment.ofUpward; split <;> rfl

/-- Mapping a list with positions. -/
theorem map_mapIdx {α β γ : Type*} (f : ℕ → α → β) (g : β → γ) (l : List α) :
    (l.mapIdx f).map g = l.mapIdx fun i a => g (f i a) :=
  List.ext_getElem (by simp) (by simp)

/-- A list mapped, then mapped with the places. -/
theorem mapIdx_map_eq {α β γ : Type*} (f : ℕ → β → γ) (g : α → β) (l : List α) :
    (l.map g).mapIdx f = l.mapIdx fun i a => f i (g a) :=
  List.ext_getElem (by simp) (by simp)

/-- **The segments of a whiskered layer.** -/
theorem layerSegments_whisker (P Q : List (TangleStrand r)) (l : TangleLayer r) (b k : ℕ) :
    layerSegments (l.whisker P Q) (b + k) =
      P.mapIdx (fun i x => .ofUpward x (b + k, i) (b + k + 1, i)) ++
        (layerSegments l k).map (shiftSegment b P.length) ++
      Q.mapIdx fun i x => .ofUpward x
        (b + k, P.length + (l.dom TangleStrand.reverse PEmpty.elim).length + i)
        (b + k + 1, P.length + (l.cod TangleStrand.reverse PEmpty.elim).length + i) := by
  obtain ⟨pw, g, qw⟩ := l
  rcases g with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals
    simp [layerSegments, Layer.whisker, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
      List.mapIdx_append, shiftSegment_ofUpward, map_mapIdx,
      List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end FoamCat
