/-
The marks of a rotated crossing.
-/
import Canon.Lemmas.FoamCategories.Comparison.RawPieces

/-!
# The marks of a rotated crossing

A crossing of `x` and `y` is rotated into a cup, a crossing of `τ y` and `x` and a cap.  The marks
of the two new boundaries are excluded along the new arcs, leaving the pieces of the first
diagram.

* `FoamCat.ColouredKR.rotatedLayers`: the three layers.
* `FoamCat.ColouredKR.excludedArcs`: the arcs left out, each tagged by the mark that goes.
* `FoamCat.ColouredKR.rawArcs_rotated`: the arcs and crossings of the three layers.
-/

namespace FoamCat.ColouredKR

open Diagram.Layered

variable {n : ℕ}

/-- The three layers that replace a crossing of `x` and `y` between `p` and `q`. -/
def rotatedLayers (p q : List (Strand n)) (x y : Strand n) (over : Bool) : List (LinkLayer n) :=
  [(p, .cup y, x :: y :: q), (p ++ [y], .cross y.reverse x (!over), y :: q),
    (p ++ [y, x], .cap y, q)]

/-- An arc with the tag that its first named end goes. -/
def tagFirst (forward : Bool) (u v : ℕ × ℕ) : Bool × (ℕ × ℕ) × (ℕ × ℕ) :=
  (!forward, coordPair forward u v)

/-- An arc with the tag that its second named end goes. -/
def tagSecond (forward : Bool) (u v : ℕ × ℕ) : Bool × (ℕ × ℕ) × (ℕ × ℕ) :=
  (forward, coordPair forward u v)

/-- The end that goes. -/
def goneCoord (A : Bool × (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  if A.1 then A.2.2 else A.2.1

/-- The end that stays. -/
def keptCoord (A : Bool × (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  if A.1 then A.2.1 else A.2.2

/-- The tags of the two ends. -/
theorem tag_ends (forward : Bool) (u v : ℕ × ℕ) :
    goneCoord (tagFirst forward u v) = u ∧ keptCoord (tagFirst forward u v) = v ∧
      goneCoord (tagSecond forward u v) = v ∧ keptCoord (tagSecond forward u v) = u := by
  cases forward <;> simp [goneCoord, keptCoord, tagFirst, tagSecond, coordPair]

/-- Straight strands whose upper ends go. -/
def straightGone (i : ℕ) : List (Strand n) → ℕ → ℕ → List (Bool × (ℕ × ℕ) × (ℕ × ℕ))
  | [], _, _ => []
  | z :: w, a, a' => tagFirst z.forward (i + 1, a') (i, a) :: straightGone i w (a + 1) (a' + 1)

/-- Straight strands without the tags. -/
theorem map_snd_straightGone (i : ℕ) : ∀ (w : List (Strand n)) (a a' : ℕ),
    (straightGone i w a a').map Prod.snd = straightArcs i w a a'
  | [], _, _ => rfl
  | z :: w, a, a' => by
    simp only [straightGone, straightArcs, List.map_cons, map_snd_straightGone i w, tagFirst]

/-- The members of the straight strands whose upper ends go. -/
theorem mem_straightGone (i : ℕ) : ∀ (w : List (Strand n)) (a a' : ℕ)
    {A : Bool × (ℕ × ℕ) × (ℕ × ℕ)}, A ∈ straightGone i w a a' →
      ∃ j, j < w.length ∧ goneCoord A = (i + 1, a' + j) ∧ keptCoord A = (i, a + j)
  | [], _, _, _, h => absurd h (by simp [straightGone])
  | z :: w, a, a', A, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨0, by simp, (tag_ends _ _ _).1, (tag_ends _ _ _).2.1⟩
    · obtain ⟨j, hj, h₁, h₂⟩ := mem_straightGone i w (a + 1) (a' + 1) h
      exact ⟨j + 1, by simpa using hj, by rw [h₁, Nat.add_assoc, Nat.add_comm 1],
        by rw [h₂, Nat.add_assoc, Nat.add_comm 1]⟩

/-- All upper ends of the straight strands go. -/
theorem exists_straightGone (i : ℕ) : ∀ (w : List (Strand n)) (a a' j : ℕ), j < w.length →
    ∃ A ∈ straightGone i w a a', goneCoord A = (i + 1, a' + j)
  | [], _, _, _, h => absurd h (by simp)
  | z :: w, a, a', 0, _ => ⟨_, List.mem_cons_self, (tag_ends _ _ _).1⟩
  | z :: w, a, a', j + 1, h => by
    obtain ⟨A, hA, hA'⟩ := exists_straightGone i w (a + 1) (a' + 1) j (by simpa using h)
    exact ⟨A, List.mem_cons_of_mem _ hA, by rw [hA', Nat.add_assoc, Nat.add_comm 1]⟩

/-- No straight strand meets the upper end of an earlier one. -/
theorem pairwise_straightGone (i : ℕ) : ∀ (w : List (Strand n)) (a a' : ℕ),
    (straightGone i w a a').Pairwise fun A B =>
      goneCoord B ≠ goneCoord A ∧ keptCoord B ≠ goneCoord A
  | [], _, _ => List.Pairwise.nil
  | z :: w, a, a' => by
    refine List.pairwise_cons.2 ⟨fun B hB => ?_, pairwise_straightGone i w (a + 1) (a' + 1)⟩
    obtain ⟨j, -, h₁, h₂⟩ := mem_straightGone i w _ _ hB
    rw [h₁, h₂, (tag_ends _ _ _).1]
    simp only [ne_eq, Prod.mk.injEq]
    omega

/-- The arcs left out above the boundary `b` when the crossing stands at the place `p.length`. -/
def excludedArcs (b : ℕ) (p q : List (Strand n)) (x y : Strand n) :
    List (Bool × (ℕ × ℕ) × (ℕ × ℕ)) :=
  let a := p.length
  [tagSecond y.forward (b + 1, a) (b + 1, a + 1), tagSecond y.forward (b + 2, a) (b + 1, a),
    tagSecond y.forward (b + 3, a) (b + 2, a), tagSecond x.forward (b + 3, a + 1) (b + 2, a + 1),
    tagFirst y.forward (b + 2, a + 2) (b + 2, a + 3)] ++
  (straightGone (b + 1) p 0 0 ++ straightGone (b + 1) (y :: q) (a + 3) (a + 3)) ++
  (straightGone b p 0 0 ++ straightGone b (x :: y :: q) a (a + 2))

/-- The arcs that stay. -/
def remainingArcs (b : ℕ) (p q : List (Strand n)) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  straightArcs (b + 2) p 0 0 ++ straightArcs (b + 2) q (p.length + 4) (p.length + 2)

/-- **The arcs and the crossing of the three layers.** -/
theorem rawArcs_rotated (b : ℕ) (p q : List (Strand n)) (x y : Strand n) (over : Bool) :
    (rawArcs b (rotatedLayers p q x y over)).Perm
        ((excludedArcs b p q x y).map Prod.snd ++ remainingArcs b p q) ∧
      rawCrossings b (rotatedLayers p q x y over) =
        rawLayerCrossings (b + 1)
          ((p ++ [y], .cross y.reverse x (!over), y :: q) : LinkLayer n) := by
  constructor
  · simp only [rotatedLayers, rawArcs, rawLayerArcs, turnArcs, excludedArcs, remainingArcs,
      Piece.cup, Piece.cap, Piece.cross, Piece.dom, Piece.cod, straightArcs_append, straightArcs,
      List.map_append, List.map_cons, map_snd_straightGone, tagFirst, tagSecond,
      List.length_nil, List.length_cons, List.length_append, List.append_nil, List.nil_append,
      List.cons_append, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
    refine List.perm_iff_count.2 fun t => ?_
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  · simp [rotatedLayers, rawCrossings, rawLayerCrossings, Piece.cup, Piece.cap, Piece.cross]

/-- **The arcs left out are ordered**: no later one meets an end that has gone. -/
theorem pairwise_excludedArcs (b : ℕ) (p q : List (Strand n)) (x y : Strand n) :
    (excludedArcs b p q x y).Pairwise fun A B =>
      goneCoord B ≠ goneCoord A ∧ keptCoord B ≠ goneCoord A := by
  have hs : ∀ (i : ℕ) (w : List (Strand n)) (c c' : ℕ) (B : Bool × (ℕ × ℕ) × (ℕ × ℕ)),
      B ∈ straightGone i w c c' → ∃ j, j < w.length ∧ goneCoord B = (i + 1, c' + j) ∧
        keptCoord B = (i, c + j) := fun i w c c' B hB => mem_straightGone i w c c' hB
  unfold excludedArcs
  refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, forall_eq_or_imp, or_false,
      forall_eq, tag_ends, ne_eq, Prod.mk.injEq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
      implies_true]
    omega
  · refine List.pairwise_append.2
      ⟨pairwise_straightGone _ _ _ _, pairwise_straightGone _ _ _ _, fun A hA B hB => ?_⟩
    obtain ⟨i, hi, h₁, -⟩ := hs _ _ _ _ A hA
    obtain ⟨j, hj, h₃, h₄⟩ := hs _ _ _ _ B hB
    simp only [h₁, h₃, h₄, ne_eq, Prod.mk.injEq]
    omega
  · intro A hA B hB
    rcases List.mem_append.1 hB with hB | hB <;>
      obtain ⟨j, hj, h₃, h₄⟩ := hs _ _ _ _ B hB <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA <;>
      rcases hA with rfl | rfl | rfl | rfl | rfl <;>
      simp only [tag_ends, h₃, h₄, ne_eq, Prod.mk.injEq] <;> omega
  · refine List.pairwise_append.2
      ⟨pairwise_straightGone _ _ _ _, pairwise_straightGone _ _ _ _, fun A hA B hB => ?_⟩
    obtain ⟨i, hi, h₁, -⟩ := hs _ _ _ _ A hA
    obtain ⟨j, hj, h₃, h₄⟩ := hs _ _ _ _ B hB
    simp only [h₁, h₃, h₄, ne_eq, Prod.mk.injEq]
    omega
  · intro A hA B hB
    rcases List.mem_append.1 hA with hA | hA
    · rcases List.mem_append.1 hB with hB | hB <;>
        obtain ⟨j, hj, h₃, h₄⟩ := hs _ _ _ _ B hB <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hA <;>
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        simp only [tag_ends, h₃, h₄, ne_eq, Prod.mk.injEq] <;> omega
    · rcases List.mem_append.1 hB with hB | hB <;>
        obtain ⟨j, hj, h₃, h₄⟩ := hs _ _ _ _ B hB <;>
        rcases List.mem_append.1 hA with hA | hA <;>
        obtain ⟨i, hi, h₁, -⟩ := hs _ _ _ _ A hA <;>
        simp only [h₁, h₃, h₄, ne_eq, Prod.mk.injEq] <;> omega

/-- The marks of the two middle boundaries are those that go. -/
theorem exists_excludedArcs (b : ℕ) (p q : List (Strand n)) (x y : Strand n) (i j : ℕ)
    (hi : i = b + 1 ∨ i = b + 2) (hj : j < p.length + 4 + q.length) :
    ∃ A ∈ excludedArcs b p q x y, goneCoord A = (i, j) := by
  unfold excludedArcs
  by_cases h₁ : j < p.length
  · rcases hi with rfl | rfl
    · obtain ⟨A, hA, e⟩ := exists_straightGone b p 0 0 j h₁
      exact ⟨A, by simp [hA], by simpa using e⟩
    · obtain ⟨A, hA, e⟩ := exists_straightGone (b + 1) p 0 0 j h₁
      exact ⟨A, by simp [hA], by simpa using e⟩
  · rcases hi with rfl | rfl
    · by_cases h₂ : j < p.length + 2
      · rcases (show j = p.length ∨ j = p.length + 1 by omega) with rfl | rfl
        · exact ⟨tagSecond y.forward (b + 2, p.length) (b + 1, p.length), by simp,
            (tag_ends _ _ _).2.2.1⟩
        · exact ⟨tagSecond y.forward (b + 1, p.length) (b + 1, p.length + 1), by simp,
            (tag_ends _ _ _).2.2.1⟩
      · obtain ⟨A, hA, e⟩ := exists_straightGone b (x :: y :: q) p.length (p.length + 2)
          (j - (p.length + 2)) (by simp; omega)
        exact ⟨A, by simp [hA], by rw [e, show p.length + 2 + (j - (p.length + 2)) = j by omega]⟩
    · by_cases h₂ : j < p.length + 3
      · rcases (show j = p.length ∨ j = p.length + 1 ∨ j = p.length + 2 by omega)
          with rfl | rfl | rfl
        · exact ⟨tagSecond y.forward (b + 3, p.length) (b + 2, p.length), by simp,
            (tag_ends _ _ _).2.2.1⟩
        · exact ⟨tagSecond x.forward (b + 3, p.length + 1) (b + 2, p.length + 1), by simp,
            (tag_ends _ _ _).2.2.1⟩
        · exact ⟨tagFirst y.forward (b + 2, p.length + 2) (b + 2, p.length + 3), by simp,
            (tag_ends _ _ _).1⟩
      · obtain ⟨A, hA, e⟩ := exists_straightGone (b + 1) (y :: q) (p.length + 3) (p.length + 3)
          (j - (p.length + 3)) (by simp; omega)
        exact ⟨A, by simp [hA], by rw [e, show p.length + 3 + (j - (p.length + 3)) = j by omega]⟩

/-- The mark that stands for a mark after the exclusion, the crossing at the place `a` above the
boundary `b`. -/
def mergedMark (b a : ℕ) (c : ℕ × ℕ) : ℕ × ℕ :=
  if c.1 ≤ b then c else if b + 3 ≤ c.1 then (c.1 - 2, c.2)
  else if c.2 < a then (b, c.2) else if c.2 = a then (b + 1, a)
  else if c.2 = a + 1 then (b + 1, if c.1 = b + 1 then a else a + 1)
  else if c.2 = a + 2 then (b, if c.1 = b + 1 then a else a + 1)
  else (b, c.2 - 2)

/-- A mark of the first diagram in the rotated one. -/
def liftedMark (b : ℕ) (c : ℕ × ℕ) : ℕ × ℕ :=
  if c.1 ≤ b then c else (c.1 + 2, c.2)

/-- The ends of each excluded arc have one image. -/
theorem mergedMark_excludedArcs (b : ℕ) (p q : List (Strand n)) (x y : Strand n)
    {A : Bool × (ℕ × ℕ) × (ℕ × ℕ)} (hA : A ∈ excludedArcs b p q x y) :
    mergedMark b p.length A.2.1 = mergedMark b p.length A.2.2 := by
  suffices h : mergedMark b p.length (goneCoord A) = mergedMark b p.length (keptCoord A) by
    revert h
    cases h' : A.1 <;> simp only [goneCoord, keptCoord, h', Bool.false_eq_true, if_false, if_true]
    · exact id
    · exact Eq.symm
  have top : ∀ j, mergedMark b p.length (b + 3, j) = (b + 1, j) := fun j => by simp [mergedMark]
  have low : ∀ j, mergedMark b p.length (b, j) = (b, j) := fun j => by simp [mergedMark]
  have left : ∀ i, i = b + 1 ∨ i = b + 2 → ∀ j, j < p.length →
      mergedMark b p.length (i, j) = (b, j) := fun i hi j hj => by
    simp only [mergedMark]
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  have right : ∀ i, i = b + 1 ∨ i = b + 2 → ∀ j, p.length + 3 ≤ j →
      mergedMark b p.length (i, j) = (b, j - 2) := fun i hi j hj => by
    simp only [mergedMark]
    split_ifs <;> simp only [Prod.mk.injEq, true_and] <;> omega
  have mid₁ : mergedMark b p.length (b + 1, p.length) = (b + 1, p.length) ∧
      mergedMark b p.length (b + 1, p.length + 1) = (b + 1, p.length) ∧
      mergedMark b p.length (b + 1, p.length + 2) = (b, p.length) := by simp [mergedMark]
  have mid₂ : mergedMark b p.length (b + 2, p.length) = (b + 1, p.length) ∧
      mergedMark b p.length (b + 2, p.length + 1) = (b + 1, p.length + 1) ∧
      mergedMark b p.length (b + 2, p.length + 2) = (b, p.length + 1) := by simp [mergedMark]
  simp only [excludedArcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with ((rfl | rfl | rfl | rfl | rfl) | hA | hA) | hA | hA
  · simp only [tag_ends, mid₁]
  · simp only [tag_ends, mid₁, mid₂]
  · simp only [tag_ends, top, mid₂]
  · simp only [tag_ends, top, mid₂]
  · simp only [tag_ends, right (b + 2) (Or.inr rfl) (p.length + 3) le_rfl, mid₂]
    simp
  all_goals obtain ⟨j, hj, h₁, h₂⟩ := mem_straightGone _ _ _ _ hA; rw [h₁, h₂]
  · rw [left (b + 1 + 1) (Or.inr rfl) _ (by omega), left _ (Or.inl rfl) _ (by omega)]
  · rw [right (b + 1 + 1) (Or.inr rfl) _ (by omega), right _ (Or.inl rfl) _ (by omega)]
  · rw [left _ (Or.inl rfl) _ (by omega), low]
  · rw [low]
    rcases j with _ | j
    · simpa using mid₁.2.2
    · rw [right _ (Or.inl rfl) _ (by omega), show p.length + 2 + (j + 1) - 2 = p.length + (j + 1)
        by omega]

/-- The remaining arcs become the straight strands of the first crossing layer. -/
theorem map_remainingArcs (b : ℕ) (p q : List (Strand n)) :
    (remainingArcs b p q).map (Prod.map (mergedMark b p.length) (mergedMark b p.length)) =
      straightArcs b p 0 0 ++ straightArcs b q (p.length + 2) (p.length + 2) := by
  have h : ∀ (w : List (Strand n)) (c d d' : ℕ), (∀ j < w.length,
      mergedMark b p.length (b + 3, c + j) = (b + 1, d' + j) ∧
        mergedMark b p.length (b + 2, d + j) = (b, d' + j)) →
      (straightArcs (b + 2) w d c).map
          (Prod.map (mergedMark b p.length) (mergedMark b p.length)) =
        straightArcs b w d' d' := by
    intro w
    induction w with
    | nil => intros; rfl
    | cons z w ih =>
      intro c d d' hw
      rw [straightArcs, straightArcs, List.map_cons]
      obtain ⟨e₁, e₂⟩ := hw 0 (by simp)
      simp only [Nat.add_zero] at e₁ e₂
      refine congrArg₂ List.cons (by cases z.forward <;> simp [coordPair, e₁, e₂]) (ih _ _ _ ?_)
      intro j hj
      have := hw (j + 1) (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
  rw [remainingArcs, List.map_append, h p 0 0 0, h q _ _ (p.length + 2)]
  · intro j _
    simp only [mergedMark]
    constructor <;> split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega
  · intro j hj
    simp only [mergedMark]
    constructor <;> split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega

/-- The crossing becomes the first one. -/
theorem map_rotatedCrossing (b : ℕ) (p q : List (Strand n)) (x y : Strand n) (over : Bool) :
    (rawLayerCrossings (b + 1)
        ((p ++ [y], .cross y.reverse x (!over), y :: q) : LinkLayer n)).map
        (fun C => (C.1, C.2.1, C.2.2.1, mergedMark b p.length ∘ C.2.2.2)) =
      rawLayerCrossings b ((p, .cross x y over, q) : LinkLayer n) := by
  rcases x with ⟨c, hc₁, hc₂, _ | _⟩ <;> rcases y with ⟨c', hc₁', hc₂', _ | _⟩ <;>
    simp [rawLayerCrossings, Piece.cross, Strand.reverse, strandCrossingSign] <;>
    funext j <;> fin_cases j <;> simp [mergedMark] <;> split_ifs <;>
    simp only [Prod.mk.injEq, true_and, and_true] <;> omega

end FoamCat.ColouredKR
