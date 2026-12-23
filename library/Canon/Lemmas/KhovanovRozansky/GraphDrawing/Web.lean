import Canon.Lemmas.CombinatorialMap.QuotientCount
import Canon.Lemmas.FoamCategories.WebDrawing.Turn
import Canon.Lemmas.KhovanovRozansky.GraphDrawing.Basic

/-!
# The web of a marked graph

The segments of a closed marked graph make up a web, in which the wide edges have the colour `2` and
the vertices are the marks and the ends of the wide edges. This web lies in the disc exactly when
the marked graph satisfies Euler's formula: both formulas count the same faces and connected pieces.

## Main results

* `KhovanovRozansky.Segment.isPlane_web_iff`

This file contains lemmas and auxiliary definitions only.
-/

open Relation

namespace KhovanovRozansky.Segment

variable {M : Type} {wide : List (Fin 4 → M)} {arcs : List (M × M)}

/-- The image of a list is that of the list of its places. -/
theorem map_eq_map_finRange {α β : Type*} (l : List α) (f : α → β) :
    l.map f = (List.finRange l.length).map fun k => f l[k] := by
  rw [← List.ofFn_eq_map]
  exact List.ext_getElem (by simp) (by simp)

/-- The joined images of the members of a list are those of its places. -/
theorem flatMap_eq_flatMap_finRange {α β : Type*} (l : List α) (f : α → List β) :
    l.flatMap f = (List.finRange l.length).flatMap fun k => f l[k] := by
  rw [List.flatMap_def, map_eq_map_finRange l, List.flatMap_def]

/-- If the segments with a mark as their value under `f` are listed, and every mark is the value of
one of them, then a function gives the segment of each mark. -/
theorem exists_eq_inl_iff {α β : Type*} {f : α → M ⊕ β} {l : List α} {L : List M}
    (hl : l.map f = L.map .inl) (hf : ∀ s m, f s = .inl m → s ∈ l) (h : L.Nodup)
    (h' : ∀ m, m ∈ L) : ∃ g : M → α, ∀ s m, f s = .inl m ↔ s = g m := by
  have hex : ∀ m, ∃ s, f s = .inl m := fun m => by
    obtain ⟨s, -, hs⟩ := List.mem_map.1 (hl ▸ List.mem_map_of_mem (h' m) : Sum.inl m ∈ l.map f)
    exact ⟨s, hs⟩
  choose g hg using hex
  refine ⟨g, fun s m => ⟨fun hs => ?_, fun hs => hs ▸ hg m⟩⟩
  exact List.inj_on_of_nodup_map (hl ▸ h.map Sum.inl_injective) (hf _ _ hs) (hf _ _ (hg m))
    (hs.trans (hg m).symm)

/-- At every mark one segment starts. -/
theorem exists_after (h : (tailMarks wide arcs).Nodup) (h' : ∀ m, m ∈ tailMarks wide arcs) :
    ∃ after : M → Segment wide arcs, ∀ s m, start s = .inl m ↔ s = after m := by
  refine exists_eq_inl_iff (l := (List.finRange wide.length).flatMap
    (fun k => [.inr (k, some 3), .inr (k, some 2)]) ++ (List.finRange arcs.length).map .inl)
    ?_ ?_ h h'
  · unfold tailMarks
    rw [flatMap_eq_flatMap_finRange wide, map_eq_map_finRange arcs]
    simp only [List.map_append, List.map_flatMap, List.map_map]
    rfl
  · rintro (k | ⟨k, _ | i⟩) m
    · simp
    · simp [start]
    · unfold start
      fin_cases i <;> simp

/-- At every mark one segment stops. -/
theorem exists_before (h : (headMarks wide arcs).Nodup) (h' : ∀ m, m ∈ headMarks wide arcs) :
    ∃ before : M → Segment wide arcs, ∀ s m, stop s = .inl m ↔ s = before m := by
  refine exists_eq_inl_iff (l := (List.finRange wide.length).flatMap
    (fun k => [.inr (k, some 0), .inr (k, some 1)]) ++ (List.finRange arcs.length).map .inl)
    ?_ ?_ h h'
  · unfold headMarks
    rw [flatMap_eq_flatMap_finRange wide, map_eq_map_finRange arcs]
    simp only [List.map_append, List.map_flatMap, List.map_map]
    rfl
  · rintro (k | ⟨k, _ | i⟩) m
    · simp
    · simp [stop]
    · unfold stop
      fin_cases i <;> simp

/-- The segments that start at a point, from left to right. -/
def leaving (after : M → Segment wide arcs) :
    M ⊕ Fin wide.length × Bool → List (Segment wide arcs)
  | .inl m => [after m]
  | .inr (k, true) => [.inr (k, some 0), .inr (k, some 1)]
  | .inr (k, false) => [.inr (k, none)]

/-- The segments that stop at a point, from left to right. -/
def entering (before : M → Segment wide arcs) :
    M ⊕ Fin wide.length × Bool → List (Segment wide arcs)
  | .inl m => [before m]
  | .inr (k, true) => [.inr (k, none)]
  | .inr (k, false) => [.inr (k, some 3), .inr (k, some 2)]

/-- The colour of a segment: `2` for a wide edge and `1` for a piece of a thin edge. -/
def colour : Segment wide arcs → ℕ
  | .inr (_, none) => 2
  | _ => 1

/-- The side of the thin edge at a mark that lies along the face on the right of an end of a
segment, for an observer who looks along the segment from this end. -/
def side : (Empty ⊕ Segment wide arcs) × Bool → M × Bool
  | (.inl e, _) => e.elim
  | (.inr (.inl k), b) => (arcs[k].1, !b)
  | (.inr (.inr (k, some i)), b) => (wide[k] i, !b)
  | (.inr (.inr (k, none)), true) => (wide[k] 1, false)
  | (.inr (.inr (k, none)), false) => (wide[k] 0, true)

/-- The four faces at a wide edge. -/
theorem alongFace_wide (k : Fin wide.length) :
    AlongFace wide arcs (wide[k] 3, true) (wide[k] 0, true) ∧
      AlongFace wide arcs (wide[k] 2, false) (wide[k] 1, false) ∧
        AlongFace wide arcs (wide[k] 0, false) (wide[k] 1, true) ∧
          AlongFace wide arcs (wide[k] 3, false) (wide[k] 2, true) :=
  have h : wide[k] ∈ wide := List.getElem_mem _
  ⟨.inr ⟨_, h, .inl ⟨rfl, rfl⟩⟩, .inr ⟨_, h, .inr (.inl ⟨rfl, rfl⟩)⟩,
    .inr ⟨_, h, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩, .inr ⟨_, h, .inr (.inr (.inr ⟨rfl, rfl⟩))⟩⟩

/-- Sides along one face lie on one connected piece. -/
theorem eqvGen_onPiece {a b : M × Bool} (h : EqvGen (AlongFace wide arcs) a b) :
    EqvGen (OnPiece wide arcs) a.1 b.1 := by
  induction h with
  | rel a b h =>
    rcases h with ⟨-, h⟩ | ⟨t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact .rel _ _ (.inl h)
    all_goals exact .rel _ _ (.inr ⟨t, ht, _, _, rfl, rfl⟩)
  | refl a => exact .refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'

section After

variable {after : M → Segment wide arcs} (ha : ∀ s m, start s = .inl m ↔ s = after m)
include ha

/-- The segments listed as starting at a point do so, and no others. -/
theorem mem_leaving {s : Segment wide arcs} {v : M ⊕ Fin wide.length × Bool} :
    s ∈ leaving after v ↔ start s = v := by
  rcases v with m | ⟨k, _ | _⟩
  · rw [ha]
    exact List.mem_singleton
  all_goals
    rcases s with j | ⟨j, _ | i⟩
    · simp [leaving, start]
    · simp [leaving, start]
    · unfold leaving start
      fin_cases i <;> simp

/-- An arc is the segment after its first mark. -/
theorem after_snd (k : Fin arcs.length) : after arcs[k].2 = .inl k :=
  ((ha _ _).1 rfl).symm

/-- The segments after the marks `x₃` and `x₄` of a wide edge enter this edge. -/
theorem after_wide (k : Fin wide.length) {i : Fin 4} (hi : ¬ i < 2) :
    after (wide[k] i) = .inr (k, some i) :=
  ((ha _ _).1 (by simp [start, hi])).symm

/-- The segment after a mark has the sides of the mark. -/
theorem eqvGen_side_after (m : M) (b : Bool) :
    EqvGen (AlongFace wide arcs) (m, !b) (side (.inr (after m), b)) := by
  have h : start (after m) = .inl m := (ha _ _).2 rfl
  revert h
  rcases after m with k | ⟨k, _ | i⟩
  · intro h
    obtain rfl := Sum.inl.inj h
    exact .rel _ _ (.inl ⟨rfl, List.getElem_mem _⟩)
  · simp [start]
  · simp only [start]
    split_ifs
    · simp
    · intro h
      obtain rfl := Sum.inl.inj h
      exact .refl _

end After

section Before

variable {before : M → Segment wide arcs} (hb : ∀ s m, stop s = .inl m ↔ s = before m)
include hb

/-- The segments listed as stopping at a point do so, and no others. -/
theorem mem_entering {s : Segment wide arcs} {v : M ⊕ Fin wide.length × Bool} :
    s ∈ entering before v ↔ stop s = v := by
  rcases v with m | ⟨k, _ | _⟩
  · rw [hb]
    exact List.mem_singleton
  all_goals
    rcases s with j | ⟨j, _ | i⟩
    · simp [entering, stop]
    · simp [entering, stop]
    · unfold entering stop
      fin_cases i <;> simp

/-- An arc is the segment before its last mark. -/
theorem before_fst (k : Fin arcs.length) : before arcs[k].1 = .inl k :=
  ((hb _ _).1 rfl).symm

/-- The segments before the marks `x₁` and `x₂` of a wide edge leave this edge. -/
theorem before_wide (k : Fin wide.length) {i : Fin 4} (hi : i < 2) :
    before (wide[k] i) = .inr (k, some i) :=
  ((hb _ _).1 (by simp [stop, hi])).symm

/-- The segment before a mark has the sides of the mark. -/
theorem side_before (a : M × Bool) : side (.inr (before a.1), !a.2) = a := by
  obtain ⟨m, b⟩ := a
  have h : stop (before m) = .inl m := (hb _ _).2 rfl
  revert h
  rcases before m with k | ⟨k, _ | i⟩
  · simp [stop, side]
  · simp [stop]
  · simp only [stop]
    split_ifs <;> simp [side]

end Before

section Web

variable [Finite M] {after before : M → Segment wide arcs}
  (ha : ∀ s m, start s = .inl m ↔ s = after m) (hb : ∀ s m, stop s = .inl m ↔ s = before m)

/-- The web of a marked graph. -/
noncomputable abbrev web : FoamCat.MarkedWeb Empty Empty.elim where
  Inner := Segment wide arcs
  colInner := colour
  numVertices := Nat.card (M ⊕ Fin wide.length × Bool)
  outs v := (leaving after ((Finite.equivFin _).symm v)).map .inr
  ins v := (entering before ((Finite.equivFin _).symm v)).map .inr
  outs_ne_nil v := by
    rcases (Finite.equivFin _).symm v with m | ⟨k, _ | _⟩ <;> simp [leaving]
  ins_ne_nil v := by
    rcases (Finite.equivFin _).symm v with m | ⟨k, _ | _⟩ <;> simp [entering]
  balanced v := by
    rcases (Finite.equivFin _).symm v with m | ⟨k, _ | _⟩
    · have h1 : start (after m) = .inl m := (ha _ _).2 rfl
      have h2 : stop (before m) = .inl m := (hb _ _).2 rfl
      have h3 : colour (after m) = 1 := by
        revert h1
        rcases after m with j | ⟨j, _ | i⟩ <;> simp [start, colour]
      have h4 : colour (before m) = 1 := by
        revert h2
        rcases before m with j | ⟨j, _ | i⟩ <;> simp [stop, colour]
      simp [leaving, entering, h3, h4]
    · simp [leaving, entering, colour]
    · simp [leaving, entering, colour]
  outs_nodup := by
    refine List.nodup_flatten.2 ⟨fun l hl => ?_, List.pairwise_ofFn.2 fun i j hij => ?_⟩
    · obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hl
      refine List.Nodup.map Sum.inr_injective ?_
      rcases (Finite.equivFin _).symm v with m | ⟨k, _ | _⟩ <;> simp [leaving]
    · intro s hs hs'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
      rw [List.mem_map_of_injective Sum.inr_injective] at hs'
      exact hij.ne ((Finite.equivFin _).symm.injective
        (((mem_leaving ha).1 hx).symm.trans ((mem_leaving ha).1 hs')))
  ins_nodup := by
    refine List.nodup_flatten.2 ⟨fun l hl => ?_, List.pairwise_ofFn.2 fun i j hij => ?_⟩
    · obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hl
      refine List.Nodup.map Sum.inr_injective ?_
      rcases (Finite.equivFin _).symm v with m | ⟨k, _ | _⟩ <;> simp [entering]
    · intro s hs hs'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
      rw [List.mem_map_of_injective Sum.inr_injective] at hs'
      exact hij.ne ((Finite.equivFin _).symm.injective
        (((mem_entering hb).1 hx).symm.trans ((mem_entering hb).1 hs')))
  inner_mem s := by
    constructor
    · refine List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨Finite.equivFin _ (start s), rfl⟩, ?_⟩
      simpa using (mem_leaving ha).2 rfl
    · refine List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨Finite.equivFin _ (stop s), rfl⟩, ?_⟩
      simpa using (mem_entering hb).2 rfl
  boundary_mem b := b.elim

/-- The ends at a vertex of the web. -/
theorem star_web (x : M ⊕ Fin wide.length × Bool) : (web ha hb).star (Finite.equivFin _ x) =
    (leaving after x).reverse.map (fun s => (.inr s, true)) ++
      (entering before x).map (fun s => (.inr s, false)) := by
  simp [FoamCat.MarkedWeb.star, web]
  rfl

/-- The starts of segments at a vertex of the web. -/
theorem mem_star_web_true {x : M ⊕ Fin wide.length × Bool} {s : Segment wide arcs} :
    (.inr s, true) ∈ (web ha hb).star (Finite.equivFin _ x) ↔ start s = x := by
  rw [star_web]
  simp [mem_leaving ha]

/-- The stops of segments at a vertex of the web. -/
theorem mem_star_web_false {x : M ⊕ Fin wide.length × Bool} {s : Segment wide arcs} :
    (.inr s, false) ∈ (web ha hb).star (Finite.equivFin _ x) ↔ stop s = x := by
  rw [star_web]
  simp [mem_entering hb]

/-- Ends along one face lie on one connected piece. -/
theorem eqvGen_flip {σ : Equiv.Perm (web ha hb).End} {x y : (web ha hb).End}
    (h : EqvGen (fun x y => σ ((web ha hb).flipEnd x) = y) x y) :
    EqvGen (fun x y => σ x = y ∨ (web ha hb).flipEnd x = y) x y := by
  induction h with
  | rel a b h => exact .trans _ _ _ (.rel _ _ (.inr rfl)) (.rel _ _ (.inl h))
  | refl a => exact .refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'

variable {σ : Equiv.Perm (web ha hb).End}
  (hσ : ∀ v, ((web ha hb).star v).map σ = ((web ha hb).star v).rotate 1)
include hσ

/-- The turn around a mark. -/
theorem turn_mark (m : M) : σ (.inr (after m), true) = (.inr (before m), false) ∧
    σ (.inr (before m), false) = (.inr (after m), true) := by
  have h := hσ (Finite.equivFin _ (.inl m))
  rw [star_web] at h
  simpa [leaving, entering] using h

/-- The turn around the end of a wide edge. -/
theorem turn_stop (k : Fin wide.length) :
    σ (.inr (.inr (k, some 1)), true) = (.inr (.inr (k, some 0)), true) ∧
      σ (.inr (.inr (k, some 0)), true) = (.inr (.inr (k, none)), false) ∧
        σ (.inr (.inr (k, none)), false) = (.inr (.inr (k, some 1)), true) := by
  have h := hσ (Finite.equivFin _ (.inr (k, true)))
  rw [star_web] at h
  simpa [leaving, entering] using h

/-- The turn around the start of a wide edge. -/
theorem turn_start (k : Fin wide.length) :
    σ (.inr (.inr (k, none)), true) = (.inr (.inr (k, some 3)), false) ∧
      σ (.inr (.inr (k, some 3)), false) = (.inr (.inr (k, some 2)), false) ∧
        σ (.inr (.inr (k, some 2)), false) = (.inr (.inr (k, none)), true) := by
  have h := hσ (Finite.equivFin _ (.inr (k, false)))
  rw [star_web] at h
  simpa [leaving, entering] using h

/-- The ends just before and just after a mark lie along the same faces. -/
theorem eqvGen_after_before (m : M) (b : Bool) :
    EqvGen (fun x y => σ ((web ha hb).flipEnd x) = y) (.inr (after m), b) (.inr (before m), b) := by
  cases b
  · exact .rel _ _ (turn_mark ha hb hσ m).1
  · exact .symm _ _ (.rel _ _ (turn_mark ha hb hσ m).2)

/-- An end lies along one face with the end just before the mark of its side. -/
theorem eqvGen_side (x : (web ha hb).End) :
    EqvGen (fun x y => σ ((web ha hb).flipEnd x) = y) x
      (.inr (before (side x).1), !(side x).2) := by
  obtain ⟨(e | k | ⟨k, _ | i⟩), b⟩ := x
  · exact e.elim
  · simp only [side, Bool.not_not, before_fst hb]
    exact .refl _
  · cases b
    · refine .symm _ _ (.rel _ _ ?_)
      simp only [side, Bool.not_true, before_wide hb k (i := 0) (by decide)]
      exact (turn_stop ha hb hσ k).2.1
    · refine .rel _ _ ?_
      simp only [side, Bool.not_false, before_wide hb k (i := 1) (by decide)]
      exact (turn_stop ha hb hσ k).2.2
  · simp only [side, Bool.not_not]
    by_cases hi : i < 2
    · rw [before_wide hb k hi]
      exact .refl _
    · have h := eqvGen_after_before ha hb hσ (wide[k] i) b
      rwa [after_wide ha k hi] at h

/-- Ends along one face have sides along one face. -/
theorem eqvGen_alongFace (x : (web ha hb).End) :
    EqvGen (AlongFace wide arcs) (side x) (side (σ ((web ha hb).flipEnd x))) := by
  have hm := turn_mark ha hb hσ
  have hs : ∀ m, side (.inr (before m), false) = (m, true) := fun m => side_before hb (m, true)
  obtain ⟨(e | k | ⟨k, _ | i⟩), b⟩ := x
  · exact e.elim
  · change EqvGen _ _ (side (σ (.inr (.inl k), !b)))
    cases b
    · have h := (hm arcs[k].2).1
      rw [after_snd ha] at h
      rw [Bool.not_false, h, hs]
      exact .symm _ _ (.rel _ _ (.inl ⟨rfl, List.getElem_mem _⟩))
    · have h := (hm arcs[k].1).2
      rw [before_fst hb] at h
      rw [Bool.not_true, h]
      exact eqvGen_side_after ha _ true
  · change EqvGen _ _ (side (σ (.inr (.inr (k, none)), !b)))
    cases b
    · rw [Bool.not_false, (turn_start ha hb hσ k).1]
      exact .symm _ _ (.rel _ _ (alongFace_wide k).1)
    · rw [Bool.not_true, (turn_stop ha hb hσ k).2.2]
      exact .refl _
  · change EqvGen _ _ (side (σ (.inr (.inr (k, some i)), !b)))
    by_cases hi : i < 2 <;> cases b
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by revert i; decide
      · rw [Bool.not_false, (turn_stop ha hb hσ k).2.1]
        exact .refl _
      · rw [Bool.not_false, (turn_stop ha hb hσ k).1]
        exact .symm _ _ (.rel _ _ (alongFace_wide k).2.2.1)
    · have h := (hm (wide[k] i)).2
      rw [before_wide hb k hi] at h
      rw [Bool.not_true, h]
      exact eqvGen_side_after ha _ true
    · have h := (hm (wide[k] i)).1
      rw [after_wide ha k hi] at h
      rw [Bool.not_false, h, hs]
      exact .refl _
    · obtain rfl | rfl : i = 2 ∨ i = 3 := by revert i; decide
      · rw [Bool.not_true, (turn_start ha hb hσ k).2.2]
        exact .rel _ _ (alongFace_wide k).2.1
      · rw [Bool.not_true, (turn_start ha hb hσ k).2.1]
        exact .rel _ _ (alongFace_wide k).2.2.2

/-- The ends just before the marks of sides along one face lie along one face. -/
theorem eqvGen_of_alongFace {a b : M × Bool} (h : AlongFace wide arcs a b) :
    EqvGen (fun x y => σ ((web ha hb).flipEnd x) = y) (.inr (before a.1), !a.2)
      (.inr (before b.1), !b.2) := by
  obtain ⟨m, b'⟩ := a
  obtain ⟨m', b⟩ := b
  rcases h with ⟨h1, h2⟩ | ⟨t, ht, h⟩
  · obtain rfl : b' = b := h1
    obtain ⟨k, hk, h3⟩ := List.getElem_of_mem h2
    have h4 := after_snd ha ⟨k, hk⟩
    have h5 := before_fst hb ⟨k, hk⟩
    simp only [Fin.getElem_fin, h3] at h4 h5
    have h6 := eqvGen_after_before ha hb hσ m (!b')
    rw [h4, ← h5] at h6
    exact h6.symm
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
    have hr : ∀ s b y, σ (s, !b) = y →
        EqvGen (fun x y => σ ((web ha hb).flipEnd x) = y) (s, b) y := fun s b y h => .rel _ _ h
    have h0 := before_wide hb ⟨k, hk⟩ (i := 0) (by decide)
    have h1 := before_wide hb ⟨k, hk⟩ (i := 1) (by decide)
    have h2 := eqvGen_after_before ha hb hσ (wide[k] 2)
    have h3 := eqvGen_after_before ha hb hσ (wide[k] 3)
    have h2' := after_wide ha ⟨k, hk⟩ (i := 2) (by decide)
    have h3' := after_wide ha ⟨k, hk⟩ (i := 3) (by decide)
    simp only [Fin.getElem_fin] at h0 h1 h2' h3'
    rw [h2'] at h2
    rw [h3'] at h3
    have ht := turn_stop ha hb hσ ⟨k, hk⟩
    have hs := turn_start ha hb hσ ⟨k, hk⟩
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    · rw [h0]
      exact ((h3 false).symm.trans _ _ _ (hr _ false _ hs.1).symm).trans _ _ _
        (hr _ false _ ht.2.1).symm
    · rw [h1]
      exact ((h2 true).symm.trans _ _ _ (hr _ true _ hs.2.2)).trans _ _ _ (hr _ true _ ht.2.2)
    · rw [h0, h1]
      exact (hr _ false _ ht.1).symm
    · exact ((h3 true).symm.trans _ _ _ (hr _ true _ hs.2.1)).trans _ _ _ (h2 false)

/-- The web has the faces of the marked graph. -/
theorem natCard_faces : Nat.card (Quot fun x y => σ ((web ha hb).flipEnd x) = y) =
    Nat.card (Quot (AlongFace wide arcs)) := by
  refine CombinatorialMapB.natCard_quot_eq_of_surjective side
    (fun a => ⟨_, side_before hb a⟩) (fun x y hxy => hxy ▸ eqvGen_alongFace ha hb hσ x)
    (fun x y hxy => ?_)
    fun a b hab => ⟨_, _, side_before hb a, side_before hb b, eqvGen_of_alongFace ha hb hσ hab⟩
  have h1 := eqvGen_side ha hb hσ x
  rw [hxy] at h1
  exact h1.trans _ _ _ (eqvGen_side ha hb hσ y).symm

/-- The web has the connected pieces of the marked graph. -/
theorem natCard_pieces : Nat.card (Quot fun x y => σ x = y ∨ (web ha hb).flipEnd x = y) =
    Nat.card (Quot (OnPiece wide arcs)) := by
  set R : (web ha hb).End → (web ha hb).End → Prop :=
    fun x y => σ x = y ∨ (web ha hb).flipEnd x = y
  have hflip : ∀ x, EqvGen (OnPiece wide arcs) (side x).1 (side ((web ha hb).flipEnd x)).1 := by
    rintro ⟨(e | k | ⟨k, _ | i⟩), _ | _⟩
    · exact e.elim
    · exact e.elim
    · exact .refl _
    · exact .refl _
    · exact .rel _ _ (.inr ⟨wide[k], List.getElem_mem _, _, _, rfl, rfl⟩)
    · exact .rel _ _ (.inr ⟨wide[k], List.getElem_mem _, _, _, rfl, rfl⟩)
    · exact .refl _
    · exact .refl _
  have hbef : ∀ m b b', EqvGen R (.inr (before m), b) (.inr (before m), b') := by
    rintro m (_ | _) (_ | _)
    · exact .refl _
    · exact .rel _ _ (.inr rfl)
    · exact .rel _ _ (.inr rfl)
    · exact .refl _
  have hface : ∀ a b, AlongFace wide arcs a b →
      EqvGen R (.inr (before a.1), true) (.inr (before b.1), true) := fun a b h =>
    ((hbef _ _ _).trans _ _ _ (eqvGen_flip ha hb (eqvGen_of_alongFace ha hb hσ h))).trans _ _ _
      (hbef _ _ _)
  have hside : ∀ m, (side (.inr (before m), true)).1 = m := fun m =>
    congrArg Prod.fst (side_before hb (m, false))
  refine CombinatorialMapB.natCard_quot_eq_of_surjective (fun x => (side x).1)
    (fun m => ⟨_, hside m⟩) ?_ (fun x y hxy => ?_) fun m m' h => ⟨_, _, hside m, hside m', ?_⟩
  · rintro x y (rfl | rfl)
    · have h := eqvGen_onPiece (eqvGen_alongFace ha hb hσ ((web ha hb).flipEnd x))
      rw [(web ha hb).flipEnd_flipEnd] at h
      exact (hflip x).trans _ _ _ h
    · exact hflip x
  · have hx := eqvGen_flip ha hb (eqvGen_side ha hb hσ x)
    have hy := eqvGen_flip ha hb (eqvGen_side ha hb hσ y)
    rw [← hxy] at hy
    exact (hx.trans _ _ _ (hbef _ _ _)).trans _ _ _ hy.symm
  · rcases h with h | ⟨t, ht, i, j, rfl, rfl⟩
    · exact hface (m, true) (m', true) (.inl ⟨rfl, h⟩)
    · have h3 := hface _ _ (.inr ⟨t, ht, .inl ⟨rfl, rfl⟩⟩)
      have h2 := hface _ _ (.inr ⟨t, ht, .inr (.inl ⟨rfl, rfl⟩)⟩)
      have h1 := hface _ _ (.inr ⟨t, ht, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩)
      have key : ∀ i, EqvGen R (.inr (before (t i)), true) (.inr (before (t 0)), true) := by
        intro i
        fin_cases i
        · exact .refl _
        · exact h1.symm
        · exact h2.trans _ _ _ h1.symm
        · exact h3
      exact (key i).trans _ _ _ (key j).symm

omit hσ in
/-- **Euler's formula for a marked graph and for its web.** -/
theorem isPlane_web_iff (hM : Nat.card M = 2 * wide.length + arcs.length) :
    (web ha hb).IsPlane ↔ IsPlanar wide arcs := by
  have hmem : ∀ e, ∃ v, e ∈ (web ha hb).star v := by
    rintro ⟨e | s, _ | _⟩
    · exact e.elim
    · exact e.elim
    · exact ⟨_, (mem_star_web_false ha hb).2 rfl⟩
    · exact ⟨_, (mem_star_web_true ha hb).2 rfl⟩
  have key : ∀ σ : Equiv.Perm (web ha hb).End,
      (∀ v, ((web ha hb).star v).map σ = ((web ha hb).star v).rotate 1) →
      (Nat.card (Quot fun x y => σ x = y) +
        Nat.card (Quot fun x y => σ ((web ha hb).flipEnd x) = y) =
          Nat.card (Empty ⊕ (web ha hb).Inner) +
            2 * Nat.card (Quot fun x y => σ x = y ∨ (web ha hb).flipEnd x = y) ↔
        IsPlanar wide arcs) := by
    intro σ hσ
    have h1 : (web ha hb).numVertices = Nat.card M + wide.length * 2 := by
      change Nat.card (M ⊕ Fin wide.length × Bool) = _
      simp [Nat.card_sum]
    have h2 : Nat.card (Empty ⊕ (web ha hb).Inner) = arcs.length + wide.length * 5 := by
      change Nat.card (Empty ⊕ (Fin arcs.length ⊕ Fin wide.length × Option (Fin 4))) = _
      simp
    rw [FoamCat.MarkedWeb.natCard_quot_turn hσ hmem, natCard_faces ha hb hσ,
      natCard_pieces ha hb hσ, h1, h2, hM]
    unfold IsPlanar
    omega
  refine ⟨fun ⟨σ, hσ, _, h⟩ => (key σ hσ).1 h, fun h => ?_⟩
  obtain ⟨σ, hσ⟩ := (web ha hb).exists_map_star_eq_rotate
  refine ⟨σ, hσ, fun x y hx => ?_, (key σ hσ).2 h⟩
  obtain ⟨v, hv⟩ := hmem x
  exact absurd hv (hx v)

end Web

end KhovanovRozansky.Segment
