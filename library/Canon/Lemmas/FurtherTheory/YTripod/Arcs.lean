/-
Three top arcs twisted by a commutator and clasped with three bottom arcs.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.BorromeanArcs

/-!
# Three clasps below a commutator

The left legs of three top arcs run through the commutator of two double crossings, as in the
diagram of the Borromean arcs; then each top arc is clasped with a bottom arc.  The signs of the
commutator change the value in degree two by multiples of the commutator of two chords between the
top arcs.

## Main definitions

* `FurtherTheory.YTripod.arcs σ`: the diagram.

## Main results

* `FurtherTheory.YTripod.component_two_compositeValue_sub`.
-/

noncomputable section

namespace FurtherTheory.YTripod

open FiniteTypeFoundations Kontsevich Relations
open BorromeanArcs (p u)

/-- The word `+ (- (+ -))`. -/
abbrev q : NonAssocWord Bool := .of false * (.of true * p)

/-- The word `+ ((- +) -)`. -/
abbrev r : NonAssocWord Bool := .of false * (.of true * .of false * .of true)

/-- The word `+ ((+ -) -)`. -/
abbrev s : NonAssocWord Bool := .of false * (.of false * .of true * .of true)

/-- Three pairs with one of them replaced. -/
abbrev place (i : Fin 3) (w : NonAssocWord Bool) : NonAssocWord Bool :=
  ![w * (p * p), p * (w * p), p * (p * w)] i

/-- The brackets of three pairs with one of them replaced. -/
abbrev shapeAt (i : Fin 3) (t : FreeMagma Unit) : FreeMagma Unit :=
  ![t * (u * u * (u * u)), u * u * (t * (u * u)), u * u * (u * u * t)] i

/-- A positive clasp of the arc in place `i` with an arc from below. -/
def clasp (i : Fin 3) : List Level :=
  [⟨.cap (shapeAt i (u * u * u)) (2 * i + 2) (hi := by fin_cases i <;> decide), place i p,
      place i (p * p), by fin_cases i <;> rfl, by fin_cases i <;> rfl, by revert i; decide⟩,
    ⟨.move true (shapeAt i u) (2 * i) u u (u * u) (hi := by fin_cases i <;> decide),
      place i (p * p), place i q, by fin_cases i <;> rfl, by fin_cases i <;> rfl,
      by revert i; decide⟩,
    ⟨.move false (shapeAt i (u * u)) (2 * i + 1) u u u (hi := by fin_cases i <;> decide), place i q,
      place i r, by fin_cases i <;> rfl, by fin_cases i <;> rfl, by revert i; decide⟩,
    ⟨.crossing false (shapeAt i (u * (u * u))) (2 * i + 1) (hi := by fin_cases i <;> decide),
      place i r, place i s, by fin_cases i <;> rfl, by fin_cases i <;> rfl, by revert i; decide⟩,
    ⟨.crossing false (shapeAt i (u * (u * u))) (2 * i + 1) (hi := by fin_cases i <;> decide),
      place i s, place i r, by fin_cases i <;> rfl, by fin_cases i <;> rfl, by revert i; decide⟩,
    ⟨.move true (shapeAt i (u * u)) (2 * i + 1) u u u (hi := by fin_cases i <;> decide), place i r,
      place i q, by fin_cases i <;> rfl, by fin_cases i <;> rfl, by revert i; decide⟩,
    ⟨.move false (shapeAt i u) (2 * i) u u (u * u) (hi := by fin_cases i <;> decide), place i q,
      place i (p * p), by fin_cases i <;> rfl, by fin_cases i <;> rfl, by revert i; decide⟩,
    ⟨.cup (shapeAt i (u * (u * u))) (2 * i) (hi := by fin_cases i <;> decide), place i (p * p),
      place i p, by fin_cases i <;> rfl, by fin_cases i <;> rfl, by revert i; decide⟩]

/-- The levels: the commutator of the left legs, three clasps and a move of brackets. -/
def levels (σ : Fin 4 → Bool) : List Level :=
  (BorromeanArcs.levels σ).take 39 ++ clasp 2 ++ clasp 1 ++ clasp 0 ++
    [⟨.move false u 0 (u * u) (u * u) (u * u) (hi := by decide), p * (p * p), p * p * p, rfl, rfl,
      by decide⟩]

/-- The threads on the cuts below the levels of a clasp, between those on the left and on the
right. -/
abbrev claspTable (l m : List (Fin 12)) (a : Fin 3) : List (List (Fin 12)) :=
  let t : Fin 12 := ⟨2 * a, by omega⟩
  let b : Fin 12 := ⟨2 * a + 6, by omega⟩
  let w := l ++ [t, t + 1, b, b + 1] ++ m
  [w, w, w, l ++ [t, b, t + 1, b + 1] ++ m, w, w, w, l ++ [b, b + 1] ++ m]

/-- The threads on the cuts: the legs of the top arcs, from the left, and those of the bottom
arcs. -/
def table : List (List (Fin 12)) :=
  (BorromeanArcs.table.take 40).map (fun l => l.map (Fin.castLE (by decide))) ++
    claspTable [0, 1, 2, 3] [] 2 ++ claspTable [0, 1] [10, 11] 1 ++
      claspTable [] [8, 9, 10, 11] 0 ++ [[6, 7, 8, 9, 10, 11]]

/-- The points of a thread, downwards. -/
def points (a : Fin 12) : List (ℕ × ℕ) :=
  (List.range table.length).filterMap fun j =>
    if a ∈ table.getD j [] then some (j, (table.getD j []).idxOf a) else none

/-- A top arc runs down its left leg, a bottom arc up its right one. -/
def walk : ArcIndex 3 3 ⊕ Fin 0 → List (ℕ × ℕ)
  | .inl (.inl i) => points ⟨2 * i.1, by omega⟩ ++ (points ⟨2 * i.1 + 1, by omega⟩).reverse
  | .inl (.inr i) => (points ⟨2 * i.1 + 7, by omega⟩).reverse ++ points ⟨2 * i.1 + 6, by omega⟩
  | .inr i => i.elim0

/-- The piece of a thread. -/
abbrev piece (a : Fin 12) : (ArcIndex 3 3 ⊕ Fin 0) × ℕ :=
  if h : a.1 < 6 then (.inl (.inl ⟨a.1 / 2, by omega⟩), a.1 % 2)
  else (.inl (.inr ⟨(a.1 - 6) / 2, by omega⟩), 1 - a.1 % 2)

/-- The threads that run downwards. -/
abbrev turned (a : Fin 12) : Bool := decide (a.1 % 2 = 0)

/-- No thread is listed twice on a cut. -/
theorem nodup_table : ∀ l ∈ table, l.Nodup := by decide +kernel

/-- The directions on the cuts are those of the threads. -/
theorem dirs_eq_table (σ : Fin 4 → Bool) :
    QTangle.dirs (bulletWord tripleWord) (levels σ) =
      table.map fun l => l.map fun a => !turned a := by
  have h : QTangle.dirs (bulletWord tripleWord) (levels fun _ => true) =
      table.map fun l => l.map fun a => !turned a := by decide +kernel
  exact h

/-- The row of a point is a row of the table. -/
theorem getD_mem_table {s : ℕ × ℕ} (h : s.2 < (table.getD s.1 []).length) :
    s.1 < table.length ∧ table.getD s.1 [] ∈ table := by
  rcases lt_or_ge s.1 table.length with hj | hj
  · refine ⟨hj, ?_⟩
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  · rw [List.getD_eq_default _ _ hj] at h
    exact absurd h (Nat.not_lt_zero _)

/-- The points of the cuts are the entries of the table. -/
theorem mem_cuts (σ : Fin 4 → Bool) {s : ℕ × ℕ} :
    s ∈ QTangle.points (bulletWord tripleWord) (levels σ) ↔
      s.2 < (table.getD s.1 []).length := by
  obtain ⟨j, i⟩ := s
  have hn : (levels σ).length + 1 = table.length := rfl
  have hd : ∀ j, ((table.map fun l => l.map fun a => !turned a).getD j []).length =
      (table.getD j []).length := fun j => by
    rcases lt_or_ge j table.length with hj | hj
    · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj,
        List.getElem_map, List.length_map]
    · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ hj]
      rfl
  simp only [QTangle.points, Kontsevich.Level.cutPoints, dirs_eq_table, hn, List.mem_flatMap,
    List.mem_range, List.mem_map, Prod.mk.injEq, hd]
  exact ⟨fun ⟨j', _, i', h, e, e'⟩ => by subst e e'; exact h,
    fun h => ⟨j, (getD_mem_table (s := (j, i)) h).1, i, h, rfl, rfl⟩⟩

/-- The points of a thread are its entries in the table. -/
theorem mem_points {s : ℕ × ℕ} {a : Fin 12} :
    s ∈ points a ↔ s.2 < (table.getD s.1 []).length ∧ thread table s = a := by
  simp only [points, List.mem_filterMap, List.mem_range, Option.ite_none_right_eq_some,
    Option.some.injEq]
  constructor
  · rintro ⟨j, -, hm, rfl⟩
    have h := List.idxOf_lt_length_of_mem hm
    exact ⟨h, by rw [thread, List.getD_eq_getElem _ _ h, List.getElem_idxOf]⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨hj, hrow⟩ := getD_mem_table h
    rw [thread, List.getD_eq_getElem _ _ h]
    exact ⟨s.1, hj, List.getElem_mem h, by rw [(nodup_table _ hrow).idxOf_getElem]⟩

/-- The points of a component are those of its two threads. -/
theorem mem_walk {s : ℕ × ℕ} {x : ArcIndex 3 3 ⊕ Fin 0} :
    s ∈ walk x ↔ s.2 < (table.getD s.1 []).length ∧ (piece (thread table s)).1 = x := by
  rcases x with (i | i) | i
  · simp only [walk, List.mem_append, List.mem_reverse, mem_points, ← and_or_left]
    refine and_congr_right fun _ => ?_
    generalize thread table s = a
    revert a i
    decide
  · simp only [walk, List.mem_append, List.mem_reverse, mem_points, ← and_or_left]
    refine and_congr_right fun _ => ?_
    generalize thread table s = a
    revert a i
    decide
  · exact i.elim0

/-- The points of a thread are listed once. -/
theorem nodup_points (a : Fin 12) : (points a).Nodup := by
  refine List.nodup_range.filterMap fun j j' b hb hb' => ?_
  simp only [Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at hb hb'
  exact congrArg Prod.fst (hb.2.trans hb'.2.symm)

/-- The points of a component are listed once. -/
theorem nodup_walk (x : ArcIndex 3 3 ⊕ Fin 0) : (walk x).Nodup := by
  rcases x with (i | i) | i
  · refine (nodup_points _).append (List.nodup_reverse.2 (nodup_points _)) fun s h h' => ?_
    have e := (mem_points.1 h).2.symm.trans (mem_points.1 (List.mem_reverse.1 h')).2
    exact absurd (congrArg Fin.val e) (by simp)
  · refine (List.nodup_reverse.2 (nodup_points _)).append (nodup_points _) fun s h h' => ?_
    have e := (mem_points.1 (List.mem_reverse.1 h)).2.symm.trans (mem_points.1 h').2
    exact absurd (congrArg Fin.val e) (by simp)
  · exact i.elim0

/-- **Three top arcs twisted by a commutator and clasped with three bottom arcs**, with the signs
`σ` of the first four crossings of the commutator. -/
def arcs (σ : Fin 4 → Bool) : QTangleDecomposition (ArcIndex 3 3 ⊕ Fin 0) where
  levels := levels σ
  top := bulletWord tripleWord
  bottom := bulletWord tripleWord
  joins := rfl
  closed := Sum.isRight
  walk := walk
  walk_nodup := fun x =>
    ⟨nodup_walk x, fun _ hs => (mem_cuts σ).2 (mem_walk.1 hs).1⟩
  covers := fun s hs =>
    ⟨_, mem_walk.2 ⟨(mem_cuts σ).1 hs, rfl⟩, fun _ h => (mem_walk.1 h).2.symm⟩
  walk_ne_nil := by decide +kernel
  walk_arc := by
    have key : ∀ a b c d, ∀ x : ArcIndex 3 3 ⊕ Fin 0, x.isRight = false →
        QTangle.enters (bulletWord tripleWord) (levels ![a, b, c, d])
            ((walk x).headD (0, 0)) = true ∧
          (walk x).map (QTangle.next? (bulletWord tripleWord) (levels ![a, b, c, d])) =
              (walk x).tail.map some ++ [none] := by
      decide +kernel
    exact key (σ 0) (σ 1) (σ 2) (σ 3)
  walk_circle := fun x h => by rcases x with x | x <;> [exact Bool.noConfusion h; exact x.elim0]
  walk_start := fun x h => by rcases x with x | x <;> [exact Bool.noConfusion h; exact x.elim0]

open StrandChord

/-- Different threads are different pieces. -/
theorem piece_injective : Function.Injective piece := by decide

/-- The threads along a component follow each other, each run through in its direction. -/
theorem walk_pairwise : ∀ x, (walk x).Pairwise fun s s' =>
    (piece (thread table s)).2 < (piece (thread table s')).2 ∨
      (thread table s = thread table s' ∧
        if turned (thread table s) then s.1 < s'.1 else s'.1 < s.1) := by
  decide +kernel

/-- The table sorts the points into threads. -/
theorem isThreading (σ : Fin 4 → Bool) :
    (arcs σ).IsThreading (thread table) piece turned := by
  refine ⟨fun s hs s' hs' ht hcut => ?_, fun s hs => mem_walk.2 ⟨(mem_cuts σ).1 hs, rfl⟩,
    fun s hs s' hs' hc hlt => ?_, fun s hs => ?_⟩
  · obtain ⟨j, i⟩ := s'
    obtain ⟨j', i'⟩ := s
    obtain rfl : j' = j := hcut
    have h₁ := (mem_cuts σ).1 hs
    have h₂ := (mem_cuts σ).1 hs'
    simp only [thread, List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] at ht
    exact (nodup_table _ (getD_mem_table h₁).2).getElem_inj_iff.1 ht
  · have h := mem_walk.2 ⟨(mem_cuts σ).1 hs, rfl⟩
    have h' := mem_walk.2 ⟨(mem_cuts σ).1 hs', rfl⟩
    rw [← hc] at h'
    have hp' := List.pairwise_iff_getElem.mp (walk_pairwise (piece (thread table s)).1) _ _
      (List.idxOf_lt_length_iff.mpr h) (List.idxOf_lt_length_iff.mpr h') hlt
    rwa [List.getElem_idxOf, List.getElem_idxOf] at hp'
  · have h := (mem_cuts σ).1 hs
    obtain ⟨hj, hrow⟩ := getD_mem_table h
    show _ = !((QTangle.dirs (bulletWord tripleWord) (levels σ)).getD s.1 []).getD s.2 false
    rw [dirs_eq_table]
    simp only [thread]
    rw [List.getD_eq_getElem (table.map _) _ (by simpa using hj), List.getElem_map,
      List.getD_eq_getElem table _ hj]
    rw [List.getD_eq_getElem table _ hj] at h
    rw [List.getD_eq_getElem (table[s.1].map _) _ (by simpa using h), List.getElem_map,
      List.getD_eq_getElem table[s.1] _ h, Bool.not_not]

/-- The products of pairs in a list put together from two. -/
theorem pairsSum_append {A : Type*} [Ring A] (l m : List A) :
    (l ++ m).pairsSum = l.pairsSum + m.pairsSum + l.sum * m.sum := by
  induction l with
  | nil => simp [List.pairsSum]
  | cons a l ih =>
    rw [List.cons_append, List.pairsSum, ih, List.pairsSum, List.sum_append, List.sum_cons, mul_add,
      add_mul]
    abel

open BorromeanArcs (half half_not half_mul_self weight)

/-- The chord between two threads. -/
abbrev threadChord (a b : Fin 12) : ChordAlgebra ℚ (Fin 12) :=
  ChordAlgebra.of ℚ (Fin 12) (Diagram.chord a b)

/-- **The products of the half chords** of the crossings know the signs only by the commutator of
two chords. -/
theorem pairsSum_sub (σ σ' : Fin 4 → Bool) :
    (crossingChords (thread table) ((levels σ).map (·.shape))).pairsSum -
        (crossingChords (thread table) ((levels σ').map (·.shape))).pairsSum =
      (weight σ - weight σ') •
        (threadChord 2 4 * threadChord 0 2 - threadChord 0 2 * threadChord 2 4) := by
  let c (τ : Fin 4 → Bool) := crossingChords (thread table) ((levels τ).map (·.shape))
  have hlist : ∀ τ, c τ = (c fun _ => true).take 12 ++
      ([0, half (τ 0) • threadChord 2 4, half (τ 1) • threadChord 4 2, 0,
        0, half (τ 2) • threadChord 0 2, half (τ 3) • threadChord 2 0, 0,
        0, half (!τ 1) • threadChord 2 4, half (!τ 0) • threadChord 4 2, 0,
        0, half (!τ 3) • threadChord 0 2, half (!τ 2) • threadChord 2 0, 0] ++
          (c fun _ => true).drop 28) := fun τ => rfl
  show (c σ).pairsSum - (c σ').pairsSum = _
  have comm : ∀ {a b : Fin 12}, a ≠ b → threadChord a b = threadChord b a := fun h => by
    rw [threadChord, threadChord, Diagram.chord_comm h]
  rw [hlist σ, hlist σ', comm (show (4 : Fin 12) ≠ 2 by decide),
    comm (show (2 : Fin 12) ≠ 0 by decide)]
  generalize (c fun _ => true).take 12 = l
  generalize (c fun _ => true).drop 28 = m
  generalize threadChord 2 4 = x
  generalize threadChord 0 2 = y
  have key : ∀ τ : Fin 4 → Bool, List.pairsSum [0, half (τ 0) • x, half (τ 1) • x, 0,
        0, half (τ 2) • y, half (τ 3) • y, 0, 0, half (!τ 1) • x, half (!τ 0) • x, 0,
        0, half (!τ 3) • y, half (!τ 2) • y, 0] =
      weight τ • (x * y - y * x) - ((4⁻¹ + 4⁻¹ : ℚ) • (x * x) + (4⁻¹ + 4⁻¹ : ℚ) • (y * y)) := by
    intro τ
    have h := BorromeanArcs.pairsSum_commutator (half (τ 0)) (half (τ 1)) (half (τ 2)) (half (τ 3))
      0 0 0 x y
    simp only [half_mul_self] at h
    refine Eq.trans ?_ (h.trans ?_)
    · simp only [half_not, neg_smul, List.pairsSum, List.sum_cons, List.sum_nil, zero_mul, zero_add,
        add_zero, mul_zero, neg_zero]
    · simp [List.pairsSum, weight]
  have hsum : ∀ τ : Fin 4 → Bool, List.sum [0, half (τ 0) • x, half (τ 1) • x, 0,
        0, half (τ 2) • y, half (τ 3) • y, 0, 0, half (!τ 1) • x, half (!τ 0) • x, 0,
        0, half (!τ 3) • y, half (!τ 2) • y, 0] = 0 := fun τ => by
    simp only [half_not, neg_smul, List.sum_cons, List.sum_nil]
    abel
  simp only [pairsSum_append, List.sum_append, key, hsum]
  module

/-- The arcs that are top arcs. -/
abbrev topOf : ArcIndex 3 3 ⊕ Fin 0 → Option (ArcIndex 3 0 ⊕ Fin 0) :=
  Sum.elim (Sum.elim (fun i => some (tripleArc i)) fun _ => none) Fin.elim0

/-- On the arcs the commutator of the chords of the twisted threads is that of the top arcs. -/
theorem glue_commutator :
    ChordAlgebra.glue ℚ piece turned
        (threadChord 2 4 * threadChord 0 2 - threadChord 0 2 * threadChord 2 4) =
      ChordAlgebra.pull ℚ topOf chordCommutator := by
  let a : Fin 3 → ArcIndex 3 3 ⊕ Fin 0 := fun i => .inl (.inl i)
  have e₁ : ∀ D : StrandChord.Diagram (Fin 12), D = Diagram.chord 2 4 * Diagram.chord 0 2 →
      D.glueSign turned = 1 ∧ D.glue piece turned =
        Diagram.chord (a 0) (a 1) * Diagram.chord (a 1) (a 2) := by
    rintro D rfl
    exact ⟨by decide +kernel, by decide +kernel⟩
  have e₂ : ∀ D : StrandChord.Diagram (Fin 12), D = Diagram.chord 0 2 * Diagram.chord 2 4 →
      D.glueSign turned = 1 ∧ D.glue piece turned =
        Diagram.chord (a 1) (a 2) * Diagram.chord (a 0) (a 1) := by
    rintro D rfl
    exact ⟨by decide +kernel, by decide +kernel⟩
  have hp : ∀ i j : Fin 3, i ≠ j →
      ChordAlgebra.pull ℚ topOf (ChordAlgebra.of ℚ _ (Diagram.chord (tripleArc i) (tripleArc j))) =
        ChordAlgebra.of ℚ _ (Diagram.chord (a i) (a j)) := fun i j hij => by
    have hf : ∀ i, Finset.univ.filter (fun x => topOf x = some (tripleArc i)) = {a i} := by decide
    rw [ChordAlgebra.pull_of_chord _ _ fun h => hij (Sum.inl_injective (Sum.inl_injective h)), hf,
      hf, Finset.sum_singleton, Finset.sum_singleton]
  simp only [threadChord, ← map_mul, map_sub, ChordAlgebra.glue_of ℚ piece_injective,
    (e₁ _ rfl).1, (e₁ _ rfl).2, (e₂ _ rfl).1, (e₂ _ rfl).2, one_smul, chordCommutator]
  simp only [map_mul, hp 0 1 (by decide), hp 1 2 (by decide)]

/-- **In degree two** the signs change the value of the diagram by multiples of the commutator of
two chords between the top arcs. -/
theorem component_two_compositeValue_sub {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0)
    (σ σ' : Fin 4 → Bool) :
    GradedCompletion.component (ChordAlgebra.degreePart ℚ _) 2 ((arcs σ).compositeValue Φ) -
        GradedCompletion.component (ChordAlgebra.degreePart ℚ _) 2 ((arcs σ').compositeValue Φ) =
      (weight σ - weight σ') • ChordAlgebra.pull ℚ topOf chordCommutator := by
  rw [(isThreading σ).component_two_compositeValue_sub (isThreading σ') piece_injective h0 h1 rfl]
  show ChordAlgebra.glue ℚ _ _
    ((crossingChords _ ((levels σ).map (·.shape))).pairsSum -
    (crossingChords _ ((levels σ').map (·.shape))).pairsSum) = _
  rw [pairsSum_sub, map_smul, glue_commutator]

end FurtherTheory.YTripod

end
