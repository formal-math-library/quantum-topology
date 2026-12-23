/-
The contraction of the wiring of a marked tangle diagram onto its root wiring: the data.
-/
import Canon.Lemmas.KhovanovRozansky.Moves.MarkCodes
import Canon.Lemmas.KhovanovRozansky.Moves.DartRoot

/-!
# From the marks of a tangle diagram to its root darts

The wiring of a marked oriented tangle diagram on its marks is contracted onto the root wiring:
all marks of a segment that meets a crossing become one variable, the marks of a segment from an
end point to an end point become the starting end point, and the marks of a closed component
without crossings become one variable.

* `KhovanovRozansky.markRoot`: the variable that a mark becomes.
* `KhovanovRozansky.rootMark`: the mark that stays for a variable.
* `KhovanovRozansky.markRank`: the rank of a mark; of the two ends of a contracted arc the one
  of larger rank disappears.
* `KhovanovRozansky.segContracted`, `KhovanovRozansky.segKept`: the arcs of a segment that are
  contracted, and the one that is kept if the segment joins two end points.
-/

namespace KhovanovRozansky

/-! ### Consecutive pairs of a list -/

section Chain

variable {α : Type}

/-- If the rank increases along a list, contracting its consecutive pairs removes all elements
but the first. -/
theorem map_contractRemoved_zip_tail_of_lt (R : α → ℕ) :
    ∀ c : List α, c.Pairwise (fun x y => R x < R y) →
      (c.zip c.tail).map (contractRemoved R) = c.tail
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: t, h => by
    have hxy : R x < R y := (List.pairwise_cons.1 h).1 y (by simp)
    have ih := map_contractRemoved_zip_tail_of_lt R (y :: t) (List.pairwise_cons.1 h).2
    simp only [List.tail_cons] at ih
    simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, ih, contractRemoved, if_pos hxy]

/-- If the rank decreases along a list, contracting its consecutive pairs removes all elements
but the last. -/
theorem map_contractRemoved_zip_tail_of_gt (R : α → ℕ) :
    ∀ c : List α, c.Pairwise (fun x y => R y < R x) →
      (c.zip c.tail).map (contractRemoved R) = c.dropLast
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: t, h => by
    have hxy : R y < R x := (List.pairwise_cons.1 h).1 y (by simp)
    have ih := map_contractRemoved_zip_tail_of_gt R (y :: t) (List.pairwise_cons.1 h).2
    simp only [List.tail_cons] at ih
    simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, ih, contractRemoved,
      if_neg (not_lt.2 hxy.le), List.dropLast_cons_cons]

/-- Consecutive elements of a list along which the rank increases. -/
theorem lt_of_mem_zip_tail (R : α → ℕ) :
    ∀ c : List α, c.Pairwise (fun x y => R x < R y) → ∀ p ∈ c.zip c.tail, R p.1 < R p.2
  | [], _, p, hp => by simp at hp
  | [_], _, p, hp => by simp at hp
  | x :: y :: t, h, p, hp => by
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact (List.pairwise_cons.1 h).1 y (by simp)
    · exact lt_of_mem_zip_tail R (y :: t) (List.pairwise_cons.1 h).2 p (by simpa using hp)

/-- Consecutive elements of a list along which the rank decreases. -/
theorem gt_of_mem_zip_tail (R : α → ℕ) :
    ∀ c : List α, c.Pairwise (fun x y => R y < R x) → ∀ p ∈ c.zip c.tail, R p.2 < R p.1
  | [], _, p, hp => by simp at hp
  | [_], _, p, hp => by simp at hp
  | x :: y :: t, h, p, hp => by
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact (List.pairwise_cons.1 h).1 y (by simp)
    · exact gt_of_mem_zip_tail R (y :: t) (List.pairwise_cons.1 h).2 p (by simpa using hp)

/-- Both members of a pair of consecutive elements of a list are in the list. -/
theorem mem_of_mem_zip_tail {c : List α} {p : α × α} (hp : p ∈ c.zip c.tail) :
    p.1 ∈ c ∧ p.2 ∈ c :=
  ⟨(List.of_mem_zip hp).1, List.mem_of_mem_tail (List.of_mem_zip hp).2⟩

/-- The consecutive pairs of a list with one more element at its end. -/
theorem zip_tail_concat : ∀ (c : List α) (hc : c ≠ []) (q : α),
    (c ++ [q]).zip (c ++ [q]).tail = c.zip c.tail ++ [(c.getLast hc, q)]
  | [], hc, _ => absurd rfl hc
  | [x], _, q => rfl
  | x :: y :: t, _, q => by
    have ih := zip_tail_concat (y :: t) (by simp) q
    simp only [List.cons_append, List.tail_cons] at ih
    simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, ih, List.getLast_cons_cons]

/-- A list is its initial segment followed by its last element, if it has one. -/
theorem dropLast_append_getLast?_toList (l : List α) : l.dropLast ++ l.getLast?.toList = l := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', x, rfl⟩ <;> simp

/-- In a list without repetition, the elements of the tail are those other than the head. -/
theorem mem_tail_iff_ne_head : ∀ {c : List α}, c.Nodup → ∀ (hne : c ≠ []) {x : α}, x ∈ c →
    (x ∈ c.tail ↔ x ≠ c.head hne)
  | [], _, hne, _, _ => absurd rfl hne
  | a :: t, hc, _, x, hx => by
    have ha : a ∉ t := (List.nodup_cons.1 hc).1
    simp only [List.tail_cons, List.head_cons]
    constructor
    · rintro hxt rfl
      exact ha hxt
    · intro hxa
      exact (List.mem_cons.1 hx).resolve_left hxa

end Chain

/-! ### Root darts -/

section Root

variable {a b : ℕ} (D : TangleB.PD a b) (o : D.Orientation)

/-- The root dart of an end point is the end point. -/
theorem rootDart_boundary (p : Fin a ⊕ Fin b) : rootDart D o (Sum.inr p) = rootBoundary D o p := by
  simp [rootDart, rootBoundary]

/-- The root dart of a dart at a crossing whose segment has an end point is that end point. -/
theorem rootDart_of_edge_boundary (x : D.Crossing × ZMod 4) (q : Fin a ⊕ Fin b)
    (h : D.edge (Sum.inl x) = Sum.inr q) : rootDart D o (Sum.inl x) = rootBoundary D o q := by
  simp [rootDart, rootBoundary, h]

end Root

/-! ### The marks and the root darts -/

section Marks

variable {a b : ℕ} (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)

/-- The closed components without crossings that carry a mark. -/
abbrev MarkedLoop : Type :=
  {l : Fin D.loops // m.loopMarks l ≠ 0}

/-- The variable that a mark becomes when the wiring of the marking is contracted: an end point
stays; a mark on a segment becomes the root dart of the segment; a mark on a closed component
without crossings becomes this component. -/
def markRoot : m.Mark o → RootDart D o ⊕ MarkedLoop D m
  | Sum.inl p => Sum.inl (rootBoundary D o p)
  | Sum.inr (Sum.inl x) => Sum.inl (rootDart D o x.1.1)
  | Sum.inr (Sum.inr x) => Sum.inr ⟨x.1, Nat.ne_of_gt x.2.pos⟩

/-- The mark that stays for a variable of the contracted wiring: the mark next to a root dart,
and the first mark of a marked closed component. -/
def rootMark : RootDart D o ⊕ MarkedLoop D m → m.Mark o
  | Sum.inl x => m.nearMark o x.1
  | Sum.inr l => m.loopMark o l.1 ⟨0, Nat.pos_of_ne_zero l.2⟩

/-- The rank of a mark: `0` for an end point; on a segment from a crossing to an end point the
marks are counted from the end point, on the other segments from the start; on a closed
component the marks are counted from the first. -/
def markRank : m.Mark o → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl x) =>
    if x.1.1.isLeft = true ∧ (D.edge x.1.1).isLeft = false then m.marks x.1.1 - x.2 else x.2 + 1
  | Sum.inr (Sum.inr x) => x.2

/-- The arcs of the segment at the dart `d` that are contracted: all of them, except the last
one if the segment joins two end points. -/
def segContracted (d : D.Dart) : List (m.Mark o × m.Mark o) :=
  if d.isLeft = false ∧ (D.edge d).isLeft = false then (m.arcsAt o d).dropLast else m.arcsAt o d

/-- The arc of the segment at the dart `d` that is kept: the last one, if the segment joins two
end points. -/
def segKept (d : D.Dart) : List (m.Mark o × m.Mark o) :=
  if d.isLeft = false ∧ (D.edge d).isLeft = false then (m.arcsAt o d).getLast?.toList else []

/-- The marks of the segment at the dart `d` that disappear: all marks in its interior, except
the first one if the segment joins two crossings. -/
def removedAt (d : D.Dart) : List (m.Mark o) :=
  if h : o.out d = true then
    if d.isLeft = true ∧ (D.edge d).isLeft = true then (List.ofFn (m.arcMark o ⟨d, h⟩)).tail
    else List.ofFn (m.arcMark o ⟨d, h⟩)
  else []

/-- The arcs of the segment at the dart `d` are its contracted arcs followed by its kept arcs. -/
theorem arcsAt_eq_append (d : D.Dart) :
    m.arcsAt o d = segContracted D o m d ++ segKept D o m d := by
  unfold segContracted segKept
  split_ifs
  · exact (dropLast_append_getLast?_toList _).symm
  · simp

/-- The ranks of the marks in the interior of a segment increase, unless the segment goes from a
crossing to an end point. -/
theorem pairwise_markRank_lt (e : {d : D.Dart // o.out d = true})
    (h : ¬(e.1.isLeft = true ∧ (D.edge e.1).isLeft = false)) :
    (List.ofFn (m.arcMark o e)).Pairwise fun x y => markRank D o m x < markRank D o m y := by
  rw [List.pairwise_ofFn]
  intro i j hij
  show (if e.1.isLeft = true ∧ (D.edge e.1).isLeft = false then m.marks e.1 - i else (i : ℕ) + 1) <
    (if e.1.isLeft = true ∧ (D.edge e.1).isLeft = false then m.marks e.1 - j else (j : ℕ) + 1)
  rw [if_neg h, if_neg h]
  exact Nat.succ_lt_succ hij

/-- The ranks of the marks in the interior of a segment from a crossing to an end point
decrease. -/
theorem pairwise_markRank_gt (e : {d : D.Dart // o.out d = true})
    (h : e.1.isLeft = true ∧ (D.edge e.1).isLeft = false) :
    (List.ofFn (m.arcMark o e)).Pairwise fun x y => markRank D o m y < markRank D o m x := by
  rw [List.pairwise_ofFn]
  intro i j hij
  show (if e.1.isLeft = true ∧ (D.edge e.1).isLeft = false then m.marks e.1 - j else (j : ℕ) + 1) <
    (if e.1.isLeft = true ∧ (D.edge e.1).isLeft = false then m.marks e.1 - i else (i : ℕ) + 1)
  rw [if_pos h, if_pos h]
  have := j.2
  have hij' : (i : ℕ) < j := hij
  omega

/-- The rank of a mark in the interior of a segment is positive. -/
theorem markRank_arcMark_pos (e : {d : D.Dart // o.out d = true}) (r : Fin (m.marks e.1)) :
    0 < markRank D o m (m.arcMark o e r) := by
  show 0 < (if e.1.isLeft = true ∧ (D.edge e.1).isLeft = false then m.marks e.1 - r
    else (r : ℕ) + 1)
  have := r.2
  split_ifs <;> omega

/-! ### The arcs of a segment -/

/-- If a segment starts at the dart `d`, its arcs are the pairs of consecutive marks on it. -/
theorem arcsAt_of_out (d : D.Dart) (h : o.out d = true) :
    m.arcsAt o d = (m.arcMarks o ⟨d, h⟩).zip (m.arcMarks o ⟨d, h⟩).tail := by
  unfold Marking.arcsAt
  rw [dif_pos h]

/-- If no segment starts at the dart `d`, there are no arcs at `d`. -/
theorem arcsAt_of_not_out (d : D.Dart) (h : ¬o.out d = true) : m.arcsAt o d = [] := by
  unfold Marking.arcsAt
  rw [dif_neg h]

/-- The marks on a segment from a crossing to a crossing are the marks in its interior. -/
theorem arcMarks_of_crossing_crossing (x y : D.Crossing × ZMod 4) (h : o.out (Sum.inl x) = true)
    (hy : D.edge (Sum.inl x) = Sum.inl y) :
    m.arcMarks o ⟨Sum.inl x, h⟩ = List.ofFn (m.arcMark o ⟨Sum.inl x, h⟩) := by
  simp [Marking.arcMarks, hy]

/-- The marks on a segment from a crossing to an end point are the marks in its interior followed by
the mark at the end point. -/
theorem arcMarks_of_crossing_boundary (x : D.Crossing × ZMod 4) (q : Fin a ⊕ Fin b)
    (h : o.out (Sum.inl x) = true) (hq : D.edge (Sum.inl x) = Sum.inr q) :
    m.arcMarks o ⟨Sum.inl x, h⟩ =
      List.ofFn (m.arcMark o ⟨Sum.inl x, h⟩) ++ [m.boundaryMark o q] := by
  simp [Marking.arcMarks, hq]

/-- The marks on a segment from an end point to a crossing are the mark at the end point followed by
the marks in its interior. -/
theorem arcMarks_of_boundary_crossing (p : Fin a ⊕ Fin b) (y : D.Crossing × ZMod 4)
    (h : o.out (Sum.inr p) = true) (hy : D.edge (Sum.inr p) = Sum.inl y) :
    m.arcMarks o ⟨Sum.inr p, h⟩ =
      m.boundaryMark o p :: List.ofFn (m.arcMark o ⟨Sum.inr p, h⟩) := by
  simp [Marking.arcMarks, hy]

/-- The marks on a segment from an end point to an end point are the mark at the first end point,
the marks in its interior and the mark at the second end point. -/
theorem arcMarks_of_boundary_boundary (p q : Fin a ⊕ Fin b) (h : o.out (Sum.inr p) = true)
    (hq : D.edge (Sum.inr p) = Sum.inr q) :
    m.arcMarks o ⟨Sum.inr p, h⟩ =
      (m.boundaryMark o p :: List.ofFn (m.arcMark o ⟨Sum.inr p, h⟩)) ++ [m.boundaryMark o q] := by
  simp [Marking.arcMarks, hq]

/-- The ranks increase along the marks of a segment that starts at an end point, its last end
point left out. -/
theorem pairwise_markRank_lt_cons (p : Fin a ⊕ Fin b) (h : o.out (Sum.inr p) = true) :
    (m.boundaryMark o p :: List.ofFn (m.arcMark o ⟨Sum.inr p, h⟩)).Pairwise
      fun x y => markRank D o m x < markRank D o m y := by
  refine List.pairwise_cons.2 ⟨?_, pairwise_markRank_lt D o m ⟨Sum.inr p, h⟩ (by simp)⟩
  intro x hx
  obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).1 hx
  exact markRank_arcMark_pos D o m _ r

/-- The ranks decrease along the marks of a segment from a crossing to an end point. -/
theorem pairwise_markRank_gt_concat (x : D.Crossing × ZMod 4) (q : Fin a ⊕ Fin b)
    (h : o.out (Sum.inl x) = true) (hq : D.edge (Sum.inl x) = Sum.inr q) :
    (List.ofFn (m.arcMark o ⟨Sum.inl x, h⟩) ++ [m.boundaryMark o q]).Pairwise
      fun x y => markRank D o m y < markRank D o m x := by
  refine List.pairwise_append.2
    ⟨pairwise_markRank_gt D o m ⟨Sum.inl x, h⟩ (by simp [hq]), List.pairwise_singleton _ _, ?_⟩
  intro z hz y hy
  obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).1 hz
  rw [List.mem_singleton.1 hy]
  exact markRank_arcMark_pos D o m _ r

/-- A mark in the interior of a segment becomes the root dart of the segment. -/
theorem markRoot_of_mem_ofFn (e : {d : D.Dart // o.out d = true}) {x : m.Mark o}
    (hx : x ∈ List.ofFn (m.arcMark o e)) : markRoot D o m x = Sum.inl (rootDart D o e.1) := by
  obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).1 hx
  rfl

/-- The marks that disappear on a segment are the ends of larger rank of its contracted arcs. -/
theorem map_contractRemoved_segContracted (d : D.Dart) :
    (segContracted D o m d).map (contractRemoved (markRank D o m)) = removedAt D o m d := by
  by_cases h : o.out d = true
  · rcases d with x | p
    · rcases hq : D.edge (Sum.inl x) with y | q
      · have h1 : segContracted D o m (Sum.inl x) = m.arcsAt o (Sum.inl x) := by
          unfold segContracted
          rw [if_neg (by simp)]
        have h2 : removedAt D o m (Sum.inl x) = (List.ofFn (m.arcMark o ⟨Sum.inl x, h⟩)).tail := by
          unfold removedAt
          rw [dif_pos h, if_pos (by simp [hq])]
        rw [h1, h2, arcsAt_of_out D o m _ h, arcMarks_of_crossing_crossing D o m x y h hq]
        exact map_contractRemoved_zip_tail_of_lt _ _
          (pairwise_markRank_lt D o m ⟨Sum.inl x, h⟩ (by simp [hq]))
      · have h1 : segContracted D o m (Sum.inl x) = m.arcsAt o (Sum.inl x) := by
          unfold segContracted
          rw [if_neg (by simp)]
        have h2 : removedAt D o m (Sum.inl x) = List.ofFn (m.arcMark o ⟨Sum.inl x, h⟩) := by
          unfold removedAt
          rw [dif_pos h, if_neg (by simp [hq])]
        rw [h1, h2, arcsAt_of_out D o m _ h, arcMarks_of_crossing_boundary D o m x q h hq,
          map_contractRemoved_zip_tail_of_gt _ _ (pairwise_markRank_gt_concat D o m x q h hq),
          List.dropLast_concat]
    · rcases hq : D.edge (Sum.inr p) with y | q
      · have h1 : segContracted D o m (Sum.inr p) = m.arcsAt o (Sum.inr p) := by
          unfold segContracted
          rw [if_neg (by simp [hq])]
        have h2 : removedAt D o m (Sum.inr p) = List.ofFn (m.arcMark o ⟨Sum.inr p, h⟩) := by
          unfold removedAt
          rw [dif_pos h, if_neg (by simp)]
        rw [h1, h2, arcsAt_of_out D o m _ h, arcMarks_of_boundary_crossing D o m p y h hq,
          map_contractRemoved_zip_tail_of_lt _ _ (pairwise_markRank_lt_cons D o m p h),
          List.tail_cons]
      · have h1 : segContracted D o m (Sum.inr p) = (m.arcsAt o (Sum.inr p)).dropLast := by
          unfold segContracted
          rw [if_pos (by simp [hq])]
        have h2 : removedAt D o m (Sum.inr p) = List.ofFn (m.arcMark o ⟨Sum.inr p, h⟩) := by
          unfold removedAt
          rw [dif_pos h, if_neg (by simp)]
        rw [h1, h2, arcsAt_of_out D o m _ h, arcMarks_of_boundary_boundary D o m p q h hq,
          zip_tail_concat _ (List.cons_ne_nil _ _), List.dropLast_concat,
          map_contractRemoved_zip_tail_of_lt _ _ (pairwise_markRank_lt_cons D o m p h),
          List.tail_cons]
  · have h1 : segContracted D o m d = [] := by
      unfold segContracted
      rw [arcsAt_of_not_out D o m d h]
      simp
    have h2 : removedAt D o m d = [] := by
      unfold removedAt
      rw [dif_neg h]
    rw [h1, h2, List.map_nil]

/-- The two ends of a contracted arc of a segment have different ranks and become the same
variable. -/
theorem segContracted_spec (d : D.Dart) (p : m.Mark o × m.Mark o)
    (hp : p ∈ segContracted D o m d) :
    markRank D o m p.1 ≠ markRank D o m p.2 ∧ markRoot D o m p.1 = markRoot D o m p.2 := by
  by_cases h : o.out d = true
  · rcases d with x | q
    · have h1 : segContracted D o m (Sum.inl x) = m.arcsAt o (Sum.inl x) := by
        unfold segContracted
        rw [if_neg (by simp)]
      rw [h1, arcsAt_of_out D o m _ h] at hp
      rcases hq : D.edge (Sum.inl x) with y | q
      · rw [arcMarks_of_crossing_crossing D o m x y h hq] at hp
        refine ⟨(lt_of_mem_zip_tail _ _
          (pairwise_markRank_lt D o m ⟨Sum.inl x, h⟩ (by simp [hq])) p hp).ne, ?_⟩
        rw [markRoot_of_mem_ofFn D o m ⟨Sum.inl x, h⟩ (mem_of_mem_zip_tail hp).1,
          markRoot_of_mem_ofFn D o m ⟨Sum.inl x, h⟩ (mem_of_mem_zip_tail hp).2]
      · rw [arcMarks_of_crossing_boundary D o m x q h hq] at hp
        refine ⟨(gt_of_mem_zip_tail _ _ (pairwise_markRank_gt_concat D o m x q h hq) p hp).ne', ?_⟩
        have key : ∀ z ∈ List.ofFn (m.arcMark o ⟨Sum.inl x, h⟩) ++ [m.boundaryMark o q],
            markRoot D o m z = Sum.inl (rootDart D o (Sum.inl x)) := by
          intro z hz
          rcases List.mem_append.1 hz with hz | hz
          · exact markRoot_of_mem_ofFn D o m ⟨Sum.inl x, h⟩ hz
          · rw [List.mem_singleton.1 hz, rootDart_of_edge_boundary D o x q hq]
            rfl
        rw [key _ (mem_of_mem_zip_tail hp).1, key _ (mem_of_mem_zip_tail hp).2]
    · have key : ∀ z ∈ m.boundaryMark o q :: List.ofFn (m.arcMark o ⟨Sum.inr q, h⟩),
          markRoot D o m z = Sum.inl (rootDart D o (Sum.inr q)) := by
        intro z hz
        rcases List.mem_cons.1 hz with hz | hz
        · rw [hz, rootDart_boundary]
          rfl
        · exact markRoot_of_mem_ofFn D o m ⟨Sum.inr q, h⟩ hz
      have hp' : p ∈ (m.boundaryMark o q :: List.ofFn (m.arcMark o ⟨Sum.inr q, h⟩)).zip
          (m.boundaryMark o q :: List.ofFn (m.arcMark o ⟨Sum.inr q, h⟩)).tail := by
        rcases hq : D.edge (Sum.inr q) with y | q'
        · have h1 : segContracted D o m (Sum.inr q) = m.arcsAt o (Sum.inr q) := by
            unfold segContracted
            rw [if_neg (by simp [hq])]
          rw [h1, arcsAt_of_out D o m _ h, arcMarks_of_boundary_crossing D o m q y h hq] at hp
          exact hp
        · have h1 : segContracted D o m (Sum.inr q) = (m.arcsAt o (Sum.inr q)).dropLast := by
            unfold segContracted
            rw [if_pos (by simp [hq])]
          rw [h1, arcsAt_of_out D o m _ h, arcMarks_of_boundary_boundary D o m q q' h hq,
            zip_tail_concat _ (List.cons_ne_nil _ _), List.dropLast_concat] at hp
          exact hp
      refine ⟨(lt_of_mem_zip_tail _ _ (pairwise_markRank_lt_cons D o m q h) p hp').ne, ?_⟩
      rw [key _ (mem_of_mem_zip_tail hp').1, key _ (mem_of_mem_zip_tail hp').2]
  · have h1 : segContracted D o m d = [] := by
      unfold segContracted
      rw [arcsAt_of_not_out D o m d h]
      simp
    rw [h1] at hp
    simp at hp

/-- The arc that is kept on a segment from an end point to an end point becomes the arc between
the two end points. -/
theorem map_segKept (d : D.Dart) :
    (segKept D o m d).map (fun p => PieceCode.arc (markRoot D o m p.1) (markRoot D o m p.2)) =
      if o.out d = true ∧ d.isLeft = false ∧ (D.edge d).isLeft = false then
        [PieceCode.arc (Sum.inl (rootDart D o d)) (Sum.inl (rootDart D o (D.edge d)))]
      else [] := by
  by_cases h : o.out d = true
  · rcases d with x | p
    · have h1 : segKept D o m (Sum.inl x) = [] := by
        unfold segKept
        rw [if_neg (by simp)]
      rw [h1, if_neg (by simp), List.map_nil]
    · rcases hq : D.edge (Sum.inr p) with y | q
      · have h1 : segKept D o m (Sum.inr p) = [] := by
          unfold segKept
          rw [if_neg (by simp [hq])]
        rw [h1, if_neg (by simp), List.map_nil]
      · have h1 : segKept D o m (Sum.inr p) = (m.arcsAt o (Sum.inr p)).getLast?.toList := by
          unfold segKept
          rw [if_pos (by simp [hq])]
        have hlast : markRoot D o m
            ((m.boundaryMark o p :: List.ofFn (m.arcMark o ⟨Sum.inr p, h⟩)).getLast
              (List.cons_ne_nil _ _)) = Sum.inl (rootDart D o (Sum.inr p)) := by
          rcases List.mem_cons.1 (List.getLast_mem (List.cons_ne_nil (m.boundaryMark o p)
            (List.ofFn (m.arcMark o ⟨Sum.inr p, h⟩)))) with hz | hz
          · rw [hz, rootDart_boundary]
            rfl
          · exact markRoot_of_mem_ofFn D o m ⟨Sum.inr p, h⟩ hz
        rw [h1, arcsAt_of_out D o m _ h, arcMarks_of_boundary_boundary D o m p q h hq,
          zip_tail_concat _ (List.cons_ne_nil _ _), List.getLast?_concat, Option.toList_some,
          if_pos ⟨h, by simp, by simp⟩, List.map_singleton, hlast, rootDart_boundary D o q]
        rfl
  · have h1 : segKept D o m d = [] := by
      unfold segKept
      rw [arcsAt_of_not_out D o m d h]
      simp
    rw [h1, if_neg (fun hh => h hh.1), List.map_nil]

/-! ### The arcs of a closed component -/

/-- The pairs of a rotated list: the consecutive pairs, and the pair of the last and the first
element. -/
theorem ofFn_rotate_pairs {α : Type} : ∀ (k : ℕ) (f : Fin k → α),
    List.ofFn (fun r => (f r, f (finRotate k r))) =
      (List.ofFn f).zip (List.ofFn f).tail ++
        if h : k ≠ 0 then [(f ⟨k - 1, by omega⟩, f ⟨0, Nat.pos_of_ne_zero h⟩)] else []
  | 0, f => by simp
  | k + 1, f => by
    rw [dif_pos (Nat.succ_ne_zero k)]
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    rw [List.getElem_ofFn]
    by_cases hi : i < k
    · rw [List.getElem_append_left (by simpa using hi), List.getElem_zip, List.getElem_ofFn,
        List.getElem_tail, List.getElem_ofFn, finRotate_of_lt hi]
    · have hik : i = k := by
        have : i < k + 1 := by simpa using h₁
        omega
      subst hik
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_zip, List.length_ofFn, List.length_tail, Nat.add_sub_cancel,
        Nat.min_eq_right (Nat.le_succ i), Nat.sub_self, List.getElem_cons_zero]
      rw [finRotate_last']

/-- The arcs of a closed component without crossings that are contracted: from each mark to the
next, except from the last mark to the first. -/
def loopContracted (l : Fin D.loops) : List (m.Mark o × m.Mark o) :=
  (List.ofFn (m.loopMark o l)).zip (List.ofFn (m.loopMark o l)).tail

/-- The arc of a marked closed component without crossings that is kept: from the last mark to
the first. -/
def loopKept (l : Fin D.loops) : List (m.Mark o × m.Mark o) :=
  if h : m.loopMarks l ≠ 0 then
    [(m.loopMark o l ⟨m.loopMarks l - 1, by omega⟩, m.loopMark o l ⟨0, Nat.pos_of_ne_zero h⟩)]
  else []

/-- The arcs of the closed component `l` are its contracted arcs followed by its kept arc, if it has
one. -/
theorem loopArcs_eq_append (l : Fin D.loops) :
    m.loopArcs o l = loopContracted D o m l ++ loopKept D o m l :=
  ofFn_rotate_pairs (m.loopMarks l) (m.loopMark o l)

/-- The ranks of the marks of a closed component increase. -/
theorem pairwise_markRank_loop (l : Fin D.loops) :
    (List.ofFn (m.loopMark o l)).Pairwise fun x y => markRank D o m x < markRank D o m y := by
  rw [List.pairwise_ofFn]
  intro i j hij
  exact hij

/-- The marks of a closed component that disappear are all but the first. -/
theorem map_contractRemoved_loopContracted (l : Fin D.loops) :
    (loopContracted D o m l).map (contractRemoved (markRank D o m)) =
      (List.ofFn (m.loopMark o l)).tail :=
  map_contractRemoved_zip_tail_of_lt _ _ (pairwise_markRank_loop D o m l)

/-- The two ends of a contracted arc of a closed component have different ranks and become the
same variable. -/
theorem loopContracted_spec (l : Fin D.loops) (p : m.Mark o × m.Mark o)
    (hp : p ∈ loopContracted D o m l) :
    markRank D o m p.1 ≠ markRank D o m p.2 ∧ markRoot D o m p.1 = markRoot D o m p.2 := by
  refine ⟨(lt_of_mem_zip_tail _ _ (pairwise_markRank_loop D o m l) p hp).ne, ?_⟩
  obtain ⟨r₁, h₁⟩ := (List.mem_ofFn' _ _).1 (mem_of_mem_zip_tail hp).1
  obtain ⟨r₂, h₂⟩ := (List.mem_ofFn' _ _).1 (mem_of_mem_zip_tail hp).2
  rw [← h₁, ← h₂]
  rfl

/-- The arc that is kept on a marked closed component becomes an arc from its variable to
itself. -/
theorem map_loopKept (l : Fin D.loops) :
    (loopKept D o m l).map (fun p => PieceCode.arc (markRoot D o m p.1) (markRoot D o m p.2)) =
      if h : m.loopMarks l ≠ 0 then
        [PieceCode.arc (Sum.inr ⟨l, h⟩ : RootDart D o ⊕ MarkedLoop D m) (Sum.inr ⟨l, h⟩)]
      else [] := by
  unfold loopKept
  split_ifs with h
  · rfl
  · rfl

/-! ### The mark next to a dart -/

/-- The marks of a segment that meets a crossing all become the root dart of the segment. -/
theorem markRoot_of_mem_arcMarks (e : {d : D.Dart // o.out d = true})
    (hne : e.1.isLeft = true ∨ (D.edge e.1).isLeft = true) (z : m.Mark o)
    (hz : z ∈ m.arcMarks o e) : markRoot D o m z = Sum.inl (rootDart D o e.1) := by
  obtain ⟨d, h⟩ := e
  rcases d with x | p
  · rcases hq : D.edge (Sum.inl x) with y | q
    · rw [arcMarks_of_crossing_crossing D o m x y h hq] at hz
      exact markRoot_of_mem_ofFn D o m ⟨Sum.inl x, h⟩ hz
    · rw [arcMarks_of_crossing_boundary D o m x q h hq] at hz
      rcases List.mem_append.1 hz with hz | hz
      · exact markRoot_of_mem_ofFn D o m ⟨Sum.inl x, h⟩ hz
      · rw [List.mem_singleton.1 hz]
        show _ = Sum.inl (rootDart D o (Sum.inl x))
        rw [rootDart_of_edge_boundary D o x q hq]
        rfl
  · rcases hq : D.edge (Sum.inr p) with y | q
    · rw [arcMarks_of_boundary_crossing D o m p y h hq] at hz
      rcases List.mem_cons.1 hz with hz | hz
      · rw [hz]
        show _ = Sum.inl (rootDart D o (Sum.inr p))
        rw [rootDart_boundary]
        rfl
      · exact markRoot_of_mem_ofFn D o m ⟨Sum.inr p, h⟩ hz
    · simp [hq] at hne

/-- The mark next to a dart becomes the root dart of the dart. -/
theorem markRoot_nearMark (d : D.Dart) :
    markRoot D o m (m.nearMark o d) = Sum.inl (rootDart D o d) := by
  rcases d with x | p
  · by_cases h : o.out (Sum.inl x) = true
    · rw [m.nearMark_start o ⟨Sum.inl x, h⟩]
      exact markRoot_of_mem_arcMarks D o m ⟨Sum.inl x, h⟩ (Or.inl rfl) _
        (List.head_mem (m.arcMarks_ne_nil o ⟨Sum.inl x, h⟩))
    · have h' : o.out (D.edge (Sum.inl x)) = true := by
        rw [o.out_edge]
        simpa using h
      have h1 := m.nearMark_edge o ⟨D.edge (Sum.inl x), h'⟩
      simp only [D.edge_edge] at h1
      rw [h1]
      refine (markRoot_of_mem_arcMarks D o m ⟨D.edge (Sum.inl x), h'⟩
        (Or.inr (by simp [D.edge_edge])) _
        (List.getLast_mem (m.arcMarks_ne_nil o ⟨D.edge (Sum.inl x), h'⟩))).trans ?_
      rw [rootDart_edge D o (d := Sum.inl x) (Or.inl rfl)]
  · rw [m.nearMark_boundary o p, rootDart_boundary]
    rfl

/-- The variable of the mark that stays for a variable is this variable. -/
theorem markRoot_rootMark (y : RootDart D o ⊕ MarkedLoop D m) :
    markRoot D o m (rootMark D o m y) = y := by
  rcases y with x | l
  · show markRoot D o m (m.nearMark o x.1) = Sum.inl x
    rw [markRoot_nearMark, rootDart_val]
  · rfl

/-- The map `rootMark D o m` is injective. -/
theorem rootMark_injective : Function.Injective (rootMark D o m) :=
  Function.LeftInverse.injective (markRoot_rootMark D o m)

/-- The code of a crossing at the marks next to it becomes its code at the root darts of its
darts. -/
theorem map_markRoot_markCrossingCode (c : D.Crossing) :
    (markCrossingCode D o m c).map (markRoot D o m) =
      ((crossingCode D o c).map (rootDart D o)).map Sum.inl := by
  simp only [markCrossingCode, complex.crossingMarks, crossingCode, PieceCode.map,
    markRoot_nearMark]

/-! ### The contracted arcs of a marked diagram -/

/-- The arcs of a marked oriented diagram that are contracted. -/
def markContracted : List (m.Mark o × m.Mark o) :=
  (allDarts D).flatMap (segContracted D o m) ++
    (List.finRange D.loops).flatMap (loopContracted D o m)

/-- The arcs of a marked oriented diagram that are kept. -/
def markKept : List (m.Mark o × m.Mark o) :=
  (allDarts D).flatMap (segKept D o m) ++ (List.finRange D.loops).flatMap (loopKept D o m)

/-- The marks that disappear. -/
def markRemoved : List (m.Mark o) :=
  (allDarts D).flatMap (removedAt D o m) ++
    (List.finRange D.loops).flatMap fun l => (List.ofFn (m.loopMark o l)).tail

/-- The arcs of a marked diagram are the contracted ones and the kept ones. -/
theorem arcs_perm : (m.arcs o).Perm (markContracted D o m ++ markKept D o m) := by
  have h1 : ((allDarts D).flatMap (m.arcsAt o)).Perm
      ((allDarts D).flatMap (segContracted D o m) ++ (allDarts D).flatMap (segKept D o m)) := by
    rw [show m.arcsAt o = fun d => segContracted D o m d ++ segKept D o m d from
      funext (arcsAt_eq_append D o m)]
    exact (List.flatMap_append_perm _ _ _).symm
  have h2 : ((List.ofFn (m.loopArcs o)).flatten).Perm
      ((List.finRange D.loops).flatMap (loopContracted D o m) ++
        (List.finRange D.loops).flatMap (loopKept D o m)) := by
    rw [List.ofFn_eq_map, ← List.flatMap_def,
      show m.loopArcs o = fun l => loopContracted D o m l ++ loopKept D o m l from
        funext (loopArcs_eq_append D o m)]
    exact (List.flatMap_append_perm _ _ _).symm
  unfold Marking.arcs markContracted markKept
  refine (h1.append h2).trans ?_
  rw [← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add]
  abel

/-- Applying `contractRemoved (markRank D o m)` to the list of contracted arcs gives the list
`markRemoved D o m`. -/
theorem map_contractRemoved_markContracted :
    (markContracted D o m).map (contractRemoved (markRank D o m)) = markRemoved D o m := by
  unfold markContracted markRemoved
  rw [List.map_append, List.map_flatMap, List.map_flatMap]
  simp only [map_contractRemoved_segContracted, map_contractRemoved_loopContracted]

/-- The two ends of a contracted arc have different ranks and become the same variable. -/
theorem markContracted_spec (p : m.Mark o × m.Mark o) (hp : p ∈ markContracted D o m) :
    markRank D o m p.1 ≠ markRank D o m p.2 ∧ markRoot D o m p.1 = markRoot D o m p.2 := by
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨d, -, hd⟩ := List.mem_flatMap.1 hp
    exact segContracted_spec D o m d p hd
  · obtain ⟨l, -, hl⟩ := List.mem_flatMap.1 hp
    exact loopContracted_spec D o m l p hl

/-- The map `m.arcMark o e` from the indices to the marks in the interior of a segment is injective.
-/
theorem arcMark_injective (e : {d : D.Dart // o.out d = true}) :
    Function.Injective (m.arcMark o e) := by
  intro r r' h
  simpa [Marking.arcMark] using h

/-- The map `m.loopMark o l` from the indices to the marks on a closed component is injective. -/
theorem loopMark_injective (l : Fin D.loops) : Function.Injective (m.loopMark o l) := by
  intro r r' h
  simpa [Marking.loopMark] using h

/-- A mark of the list `removedAt D o m d` is a mark in the interior of the segment that starts at
`d`. -/
theorem mem_removedAt {d : D.Dart} {x : m.Mark o} (hx : x ∈ removedAt D o m d) :
    ∃ h : o.out d = true, ∃ r, m.arcMark o ⟨d, h⟩ r = x := by
  unfold removedAt at hx
  split_ifs at hx with h hcc
  · exact ⟨h, (List.mem_ofFn' _ _).1 (List.mem_of_mem_tail hx)⟩
  · exact ⟨h, (List.mem_ofFn' _ _).1 hx⟩
  · simp at hx

/-- The list `removedAt D o m d` has no repetition. -/
theorem nodup_removedAt (d : D.Dart) : (removedAt D o m d).Nodup := by
  unfold removedAt
  split_ifs with h hcc
  · exact ((List.nodup_ofFn.2 (arcMark_injective D o m ⟨d, h⟩)).sublist (List.tail_sublist _))
  · exact List.nodup_ofFn.2 (arcMark_injective D o m ⟨d, h⟩)
  · exact List.nodup_nil

/-- The marks that disappear are pairwise different. -/
theorem nodup_markRemoved : (markRemoved D o m).Nodup := by
  unfold markRemoved
  refine List.nodup_append.2 ⟨List.nodup_flatMap.2 ⟨fun d _ => nodup_removedAt D o m d, ?_⟩,
    List.nodup_flatMap.2 ⟨fun l _ => (List.nodup_ofFn.2 (loopMark_injective D o m l)).sublist
      (List.tail_sublist _), ?_⟩, ?_⟩
  · refine (nodup_allDarts_code D).imp ?_
    intro d d' hdd' x hx hx'
    obtain ⟨h, r, rfl⟩ := mem_removedAt D o m hx
    obtain ⟨h', r', hr'⟩ := mem_removedAt D o m hx'
    simp only [Marking.arcMark, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, Subtype.mk.injEq]
      at hr'
    exact hdd' hr'.1.symm
  · refine (List.nodup_finRange D.loops).imp ?_
    intro l l' hll' x hx hx'
    obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).1 (List.mem_of_mem_tail hx)
    obtain ⟨r', hr'⟩ := (List.mem_ofFn' _ _).1 (List.mem_of_mem_tail hx')
    simp only [Marking.loopMark, Sum.inr.injEq, Sigma.mk.injEq] at hr'
    exact hll' hr'.1.symm
  · intro x hx y hy hxy
    obtain ⟨d, -, hd⟩ := List.mem_flatMap.1 hx
    obtain ⟨l, -, hl⟩ := List.mem_flatMap.1 hy
    obtain ⟨h, r, rfl⟩ := mem_removedAt D o m hd
    obtain ⟨r', hr'⟩ := (List.mem_ofFn' _ _).1 (List.mem_of_mem_tail hl)
    rw [← hxy] at hr'
    simp [Marking.arcMark, Marking.loopMark] at hr'

/-- The mark that stays for the root dart of an end point `p` is the mark at `p`. -/
theorem rootMark_boundary (p : Fin a ⊕ Fin b) :
    rootMark D o m (Sum.inl (rootBoundary D o p)) = m.boundaryMark o p :=
  m.nearMark_boundary o p

/-- The marks that disappear are those that do not stay for a variable. -/
theorem mem_markRemoved_iff (x : m.Mark o) :
    x ∉ Set.range (rootMark D o m) ↔ x ∈ markRemoved D o m := by
  unfold markRemoved
  rcases x with p | ⟨e, r⟩ | ⟨l, r⟩
  · constructor
    · intro h
      exact absurd ⟨Sum.inl (rootBoundary D o p), rootMark_boundary D o m p⟩ h
    · intro h
      exfalso
      rcases List.mem_append.1 h with h | h
      · obtain ⟨d, -, hd⟩ := List.mem_flatMap.1 h
        obtain ⟨h', r', hr'⟩ := mem_removedAt D o m hd
        simp [Marking.arcMark] at hr'
      · obtain ⟨l, -, hl⟩ := List.mem_flatMap.1 h
        obtain ⟨r', hr'⟩ := (List.mem_ofFn' _ _).1 (List.mem_of_mem_tail hl)
        simp [Marking.loopMark] at hr'
  · obtain ⟨d, h⟩ := e
    have hmem : (Sum.inr (Sum.inl ⟨⟨d, h⟩, r⟩) : m.Mark o) ∈
        (allDarts D).flatMap (removedAt D o m) ++
          (List.finRange D.loops).flatMap (fun l => (List.ofFn (m.loopMark o l)).tail) ↔
        (Sum.inr (Sum.inl ⟨⟨d, h⟩, r⟩) : m.Mark o) ∈ removedAt D o m d := by
      constructor
      · intro hx
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨d', -, hd'⟩ := List.mem_flatMap.1 hx
          obtain ⟨h', r', hr'⟩ := mem_removedAt D o m hd'
          simp only [Marking.arcMark, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq,
            Subtype.mk.injEq] at hr'
          obtain ⟨rfl, -⟩ := hr'
          exact hd'
        · obtain ⟨l, -, hl⟩ := List.mem_flatMap.1 hx
          obtain ⟨r', hr'⟩ := (List.mem_ofFn' _ _).1 (List.mem_of_mem_tail hl)
          simp [Marking.loopMark] at hr'
      · intro hx
        exact List.mem_append_left _ (List.mem_flatMap.2 ⟨d, mem_allDarts D d, hx⟩)
    rw [hmem]
    have hxI : (Sum.inr (Sum.inl ⟨⟨d, h⟩, r⟩) : m.Mark o) ∈ List.ofFn (m.arcMark o ⟨d, h⟩) :=
      (List.mem_ofFn' _ _).2 ⟨r, rfl⟩
    -- a variable whose mark is this mark is the root dart of the segment
    have hroot : ∀ y, rootMark D o m y = (Sum.inr (Sum.inl ⟨⟨d, h⟩, r⟩) : m.Mark o) →
        y = Sum.inl (rootDart D o d) := by
      intro y hy
      have h1 := markRoot_rootMark D o m y
      rw [hy] at h1
      exact h1.symm
    by_cases hcc : d.isLeft = true ∧ (D.edge d).isLeft = true
    · have hne : List.ofFn (m.arcMark o ⟨d, h⟩) ≠ [] := List.ne_nil_of_mem hxI
      have hroot' : rootDart D o d = ⟨d, Or.inr ⟨h, hcc.2⟩⟩ :=
        rootDart_val D o ⟨d, Or.inr ⟨h, hcc.2⟩⟩
      have hnear : m.nearMark o d = (List.ofFn (m.arcMark o ⟨d, h⟩)).head hne := by
        rw [m.nearMark_start o ⟨d, h⟩]
        unfold Marking.firstMark
        congr 1
        rcases d with x | p
        · rcases hq : D.edge (Sum.inl x) with y | q
          · exact arcMarks_of_crossing_crossing D o m x y h hq
          · simp [hq] at hcc
        · simp at hcc
      have h2 : removedAt D o m d = (List.ofFn (m.arcMark o ⟨d, h⟩)).tail := by
        unfold removedAt
        rw [dif_pos h, if_pos hcc]
      rw [h2, mem_tail_iff_ne_head (List.nodup_ofFn.2 (arcMark_injective D o m ⟨d, h⟩)) hne hxI,
        ← hnear]
      constructor
      · intro hx hx'
        exact hx ⟨Sum.inl ⟨d, Or.inr ⟨h, hcc.2⟩⟩, hx'.symm⟩
      · rintro hx ⟨y, hy⟩
        have hy' := hroot y hy
        rw [hroot'] at hy'
        subst hy'
        exact hx hy.symm
    · have h2 : removedAt D o m d = List.ofFn (m.arcMark o ⟨d, h⟩) := by
        unfold removedAt
        rw [dif_pos h, if_neg hcc]
      rw [h2]
      refine ⟨fun _ => hxI, fun _ => ?_⟩
      rintro ⟨y, hy⟩
      have hy' := hroot y hy
      subst hy'
      rcases d with x | p
      · rcases hq : D.edge (Sum.inl x) with y | q
        · simp [hq] at hcc
        · rw [rootDart_of_edge_boundary D o x q hq, rootMark_boundary] at hy
          simp [Marking.boundaryMark] at hy
      · rw [rootDart_boundary, rootMark_boundary] at hy
        simp [Marking.boundaryMark] at hy
  · have hmem : (Sum.inr (Sum.inr ⟨l, r⟩) : m.Mark o) ∈
        (allDarts D).flatMap (removedAt D o m) ++
          (List.finRange D.loops).flatMap (fun l => (List.ofFn (m.loopMark o l)).tail) ↔
        (Sum.inr (Sum.inr ⟨l, r⟩) : m.Mark o) ∈ (List.ofFn (m.loopMark o l)).tail := by
      constructor
      · intro hx
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨d', -, hd'⟩ := List.mem_flatMap.1 hx
          obtain ⟨h', r', hr'⟩ := mem_removedAt D o m hd'
          simp [Marking.arcMark] at hr'
        · obtain ⟨l', -, hl'⟩ := List.mem_flatMap.1 hx
          obtain ⟨r', hr'⟩ := (List.mem_ofFn' _ _).1 (List.mem_of_mem_tail hl')
          simp only [Marking.loopMark, Sum.inr.injEq, Sigma.mk.injEq] at hr'
          obtain ⟨rfl, -⟩ := hr'
          exact hl'
      · intro hx
        exact List.mem_append_right _ (List.mem_flatMap.2 ⟨l, List.mem_finRange l, hx⟩)
    rw [hmem]
    have hxI : (Sum.inr (Sum.inr ⟨l, r⟩) : m.Mark o) ∈ List.ofFn (m.loopMark o l) :=
      (List.mem_ofFn' _ _).2 ⟨r, rfl⟩
    have hne : List.ofFn (m.loopMark o l) ≠ [] := List.ne_nil_of_mem hxI
    have hl : m.loopMarks l ≠ 0 := Nat.ne_of_gt r.pos
    rw [mem_tail_iff_ne_head (List.nodup_ofFn.2 (loopMark_injective D o m l)) hne hxI,
      List.head_ofFn]
    constructor
    · intro hx hx'
      exact hx ⟨Sum.inr ⟨l, hl⟩, hx'.symm⟩
    · rintro hx ⟨y, hy⟩
      have h1 := markRoot_rootMark D o m y
      rw [hy] at h1
      have hy' : y = Sum.inr ⟨l, hl⟩ := h1.symm
      subst hy'
      exact hx hy.symm

end Marks

end KhovanovRozansky
