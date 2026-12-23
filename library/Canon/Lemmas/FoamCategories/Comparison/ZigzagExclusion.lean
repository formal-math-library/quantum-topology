/-
A zigzag can be left out.
-/
import Canon.Lemmas.FoamCategories.Comparison.CrossingRotation

/-!
# Zigzags

The marks of a zigzag in a strand are excluded along its arcs, so the diagram without it has the
same homology of the complexes of the factors.

* `FoamCat.ColouredKR.zigzagLayers`: the two layers of a zigzag to the left or to the right.
* `FoamCat.ColouredKR.sameTotal_zigzag`: the exclusion.
-/

namespace FoamCat.ColouredKR

open Diagram.Layered

variable {n : ℕ}

/-- A zigzag in the strand `z` between `p` and `q`, its turns to the left of it or to the right. -/
def zigzagLayers (left : Bool) (p q : List (Strand n)) (z : Strand n) : List (LinkLayer n) :=
  if left then [(p ++ [z], .cup z.reverse, q), (p, .cap z.reverse, z :: q)]
  else [(p, .cup z, z :: q), (p ++ [z], .cap z, q)]

/-- The arcs left out above the boundary `b`, each tagged by the mark that goes. -/
def zigzagArcs (left : Bool) (b : ℕ) (p q : List (Strand n)) (z : Strand n) :
    List (Bool × (ℕ × ℕ) × (ℕ × ℕ)) :=
  let a := p.length
  if left then
    straightGone (b + 1) p 0 0 ++ straightGone (b + 1) (z :: q) (a + 2) a ++
      [tagSecond z.reverse.forward (b + 1, a + 1) (b + 1, a + 2),
        tagSecond z.reverse.forward (b + 1, a) (b + 1, a + 1)] ++
      (straightGone b (p ++ [z]) 0 0 ++ straightGone b q (a + 1) (a + 3))
  else
    straightGone (b + 1) (p ++ [z]) 0 0 ++ straightGone (b + 1) q (a + 3) (a + 1) ++
      [tagFirst z.forward (b + 1, a) (b + 1, a + 1),
        tagFirst z.forward (b + 1, a + 1) (b + 1, a + 2)] ++
      (straightGone b p 0 0 ++ straightGone b (z :: q) a (a + 2))

/-- The mark that stands for a mark once the zigzag at the place `a` above `b` is left out. -/
def unzigMark (b a : ℕ) (c : ℕ × ℕ) : ℕ × ℕ :=
  if c.1 ≤ b then c else if b + 2 ≤ c.1 then (c.1 - 2, c.2)
  else (b, if c.2 ≤ a then c.2 else if c.2 ≤ a + 2 then a else c.2 - 2)

/-- The arcs of a zigzag are those left out. -/
theorem rawArcs_zigzag (left : Bool) (b : ℕ) (p q : List (Strand n)) (z : Strand n) :
    (rawArcs b (zigzagLayers left p q z)).Perm ((zigzagArcs left b p q z).map Prod.snd) ∧
      rawCrossings b (zigzagLayers left p q z) = [] := by
  cases left
  all_goals
    refine ⟨?_, by simp [zigzagLayers, rawCrossings, rawLayerCrossings, Piece.cup, Piece.cap]⟩
    simp only [zigzagLayers, zigzagArcs, if_true, if_false, Bool.false_eq_true, rawArcs,
      rawLayerArcs, turnArcs, Piece.cup, Piece.cap, Piece.dom, Piece.cod, straightArcs_append,
      straightArcs, List.map_append, List.map_cons, List.map_nil, map_snd_straightGone, tagFirst,
      tagSecond, List.length_nil, List.length_cons, List.length_append, List.append_nil,
      Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
    refine List.perm_iff_count.2 fun t => ?_
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega

/-- What each arc left out does. -/
theorem mem_zigzagArcs {left : Bool} {b : ℕ} {p q : List (Strand n)} {z : Strand n}
    {A : Bool × (ℕ × ℕ) × (ℕ × ℕ)} (hA : A ∈ zigzagArcs left b p q z) :
    ((goneCoord A).1 = b + 1 ∨ (goneCoord A).1 = b + 2) ∧ goneCoord A ≠ keptCoord A ∧
      unzigMark b p.length A.2.1 = unzigMark b p.length A.2.2 := by
  suffices h : ((goneCoord A).1 = b + 1 ∨ (goneCoord A).1 = b + 2) ∧ goneCoord A ≠ keptCoord A ∧
      unzigMark b p.length (goneCoord A) = unzigMark b p.length (keptCoord A) by
    refine ⟨h.1, h.2.1, ?_⟩
    have h' := h.2.2
    revert h'
    cases h'' : A.1 <;> simp only [goneCoord, keptCoord, h'', Bool.false_eq_true, if_false, if_true]
    · exact id
    · exact Eq.symm
  cases left <;>
    simp only [zigzagArcs, if_true, if_false, Bool.false_eq_true, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hA <;>
    rcases hA with ((hA | hA) | rfl | rfl) | hA | hA
  all_goals first
    | (obtain ⟨j, hj, h₁, h₂⟩ := mem_straightGone _ _ _ _ hA
       rw [h₁, h₂]
       simp only [unzigMark, ne_eq, Prod.mk.injEq, List.length_append, List.length_cons,
         List.length_nil, or_true, true_or, true_and] at hj ⊢
       refine ⟨by omega, ?_⟩
       split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega)
    | simp [tag_ends, unzigMark]

/-- The arcs left out are ordered. -/
theorem pairwise_zigzagArcs (left : Bool) (b : ℕ) (p q : List (Strand n)) (z : Strand n) :
    (zigzagArcs left b p q z).Pairwise fun A B =>
      goneCoord B ≠ goneCoord A ∧ keptCoord B ≠ goneCoord A := by
  have hsep : ∀ {i : ℕ} {w w' : List (Strand n)} {c c' d d' : ℕ}, c' + w.length ≤ d' →
      ∀ A ∈ straightGone i w c c', ∀ B ∈ straightGone i w' d d',
        goneCoord B ≠ goneCoord A ∧ keptCoord B ≠ goneCoord A := by
    intro i w w' c c' d d' h A hA B hB
    obtain ⟨j, hj, h₁, -⟩ := mem_straightGone _ _ _ _ hA
    obtain ⟨j', -, h₃, h₄⟩ := mem_straightGone _ _ _ _ hB
    simp only [h₁, h₃, h₄, ne_eq, Prod.mk.injEq]
    omega
  cases left <;>
    simp only [zigzagArcs, if_true, if_false, Bool.false_eq_true] <;>
    refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨List.pairwise_append.2
      ⟨pairwise_straightGone _ _ _ _, pairwise_straightGone _ _ _ _, hsep (by simp)⟩,
        ?_, fun A hA B hB => ?_⟩,
      List.pairwise_append.2
        ⟨pairwise_straightGone _ _ _ _, pairwise_straightGone _ _ _ _, hsep (by simp)⟩,
      fun A hA B hB => ?_⟩
  all_goals first
    | (simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, tag_ends, ne_eq, Prod.mk.injEq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
        implies_true]
       omega)
    | (simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hA hB
       rcases hA with (hA | hA) | rfl | rfl
       iterate 2
         obtain ⟨j, hj, h₁, h₂⟩ := mem_straightGone _ _ _ _ hA
         rcases hB with hB | hB <;> obtain ⟨j', hj', h₃, h₄⟩ := mem_straightGone _ _ _ _ hB <;>
           simp only [h₁, h₃, h₄, ne_eq, Prod.mk.injEq] <;> omega
       all_goals
         rcases hB with hB | hB <;> obtain ⟨j', hj', h₃, h₄⟩ := mem_straightGone _ _ _ _ hB <;>
           simp only [tag_ends, h₃, h₄, ne_eq, Prod.mk.injEq, List.length_append, List.length_cons,
             List.length_nil] at hj' ⊢ <;> omega)
    | (simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hA hB
       rcases hA with hA | hA <;> obtain ⟨j, hj, h₁, h₂⟩ := mem_straightGone _ _ _ _ hA <;>
        rcases hB with rfl | rfl <;>
        simp only [h₁, tag_ends, ne_eq, Prod.mk.injEq, List.length_append, List.length_cons,
          List.length_nil] at hj ⊢ <;> omega)

/-- The marks of the two upper boundaries go. -/
theorem exists_zigzagArcs (left : Bool) (b : ℕ) (p q : List (Strand n)) (z : Strand n) {i j : ℕ}
    (h : i = b + 1 ∧ j < p.length + 3 + q.length ∨ i = b + 2 ∧ j < p.length + 1 + q.length) :
    ∃ A ∈ zigzagArcs left b p q z, goneCoord A = (i, j) := by
  have sg : ∀ (i : ℕ) (w : List (Strand n)) (c c' j : ℕ), c' ≤ j → j < c' + w.length →
      ∃ A ∈ straightGone i w c c', goneCoord A = (i + 1, j) := fun i w c c' j h₁ h₂ => by
    obtain ⟨A, hA, e⟩ := exists_straightGone i w c c' (j - c') (by omega)
    exact ⟨A, hA, by rw [e, Nat.add_sub_cancel' h₁]⟩
  rcases h with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;> cases left <;>
    simp only [zigzagArcs, if_true, if_false, Bool.false_eq_true]
  · by_cases h₁ : j < p.length
    · obtain ⟨A, hA, e⟩ := sg b p 0 0 j (Nat.zero_le _) (by omega)
      exact ⟨A, by simp [hA], e⟩
    · by_cases h₂ : j = p.length
      · subst h₂
        exact ⟨_, List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self),
          (tag_ends _ _ _).1⟩
      by_cases h₃ : j = p.length + 1
      · subst h₃
        exact ⟨_, List.mem_append_left _ (List.mem_append_right _
          (List.mem_cons_of_mem _ List.mem_cons_self)), (tag_ends _ _ _).1⟩
      obtain ⟨A, hA, e⟩ := sg b (z :: q) p.length (p.length + 2) j (by omega) (by simp; omega)
      exact ⟨A, by simp [hA], e⟩
  · by_cases h₁ : j < p.length + 1
    · obtain ⟨A, hA, e⟩ := sg b (p ++ [z]) 0 0 j (Nat.zero_le _) (by simp; omega)
      exact ⟨A, by simp [hA], e⟩
    · by_cases h₂ : j = p.length + 2
      · subst h₂
        exact ⟨_, List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self),
          (tag_ends _ _ _).2.2.1⟩
      by_cases h₃ : j = p.length + 1
      · subst h₃
        exact ⟨_, List.mem_append_left _ (List.mem_append_right _
          (List.mem_cons_of_mem _ List.mem_cons_self)), (tag_ends _ _ _).2.2.1⟩
      obtain ⟨A, hA, e⟩ := sg b q (p.length + 1) (p.length + 3) j (by omega) (by omega)
      exact ⟨A, by simp [hA], e⟩
  · by_cases h₁ : j < p.length + 1
    · obtain ⟨A, hA, e⟩ := sg (b + 1) (p ++ [z]) 0 0 j (Nat.zero_le _) (by simp; omega)
      exact ⟨A, by simp [hA], e⟩
    · obtain ⟨A, hA, e⟩ := sg (b + 1) q (p.length + 3) (p.length + 1) j (by omega) (by omega)
      exact ⟨A, by simp [hA], e⟩
  · by_cases h₁ : j < p.length
    · obtain ⟨A, hA, e⟩ := sg (b + 1) p 0 0 j (Nat.zero_le _) (by omega)
      exact ⟨A, by simp [hA], e⟩
    · obtain ⟨A, hA, e⟩ := sg (b + 1) (z :: q) (p.length + 2) p.length j (by omega)
        (by simp; omega)
      exact ⟨A, by simp [hA], e⟩

/-- The colour of a mark is that of its image. -/
theorem colour_unzigMark {b : ℕ} {p q : List (Strand n)} {z : Strand n}
    {w w' : ℕ → List (Strand n)} (low : ∀ i ≤ b, w' i = w i)
    (high : ∀ i, w' (b + 2 + i) = w (b + i)) (w₀ : w b = p ++ z :: q)
    (m₁ : w' (b + 1) = p ++ z :: z.reverse :: z :: q) {i j c : ℕ}
    (hc : ((w' i)[j]?).map Strand.colour = some c) :
    ((w (unzigMark b p.length (i, j)).1)[(unzigMark b p.length (i, j)).2]?).map
      Strand.colour = some c := by
  simp only [unzigMark]
  by_cases h₁ : i ≤ b
  · simpa [h₁, ← low i h₁] using hc
  by_cases h₂ : b + 2 ≤ i
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h₂
    rw [high] at hc
    simpa [h₁, h₂, show b + 2 + m - 2 = b + m by omega] using hc
  obtain rfl : i = b + 1 := by omega
  by_cases hj : j < p.length
  · simpa [hj, hj.le, m₁, w₀, List.getElem?_append_left] using hc
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hj)
  have sub : ∀ t, p.length + (t + 3) - 2 = p.length + (t + 1) := fun t => by omega
  rcases t with _ | _ | _ | t <;>
    simp [m₁, w₀, List.getElem?_append_right, Nat.add_assoc, sub] at hc ⊢ <;>
    simpa using hc

variable {k : Type} [Field k] [CharZero k]

/-- **A zigzag can be left out.** -/
theorem sameTotal_zigzag (left : Bool) (B C : List (LinkLayer n)) (p q : List (Strand n))
    (z : Strand n) (D' D : LinkDiagram n) (hD' : D'.1 = B ++ zigzagLayers left p q z ++ C)
    (hD : D.1 = B ++ C)
    (χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k)
    (hχ : ∀ a b positive t t', CrossingStep positive t t' →
      MarkedWeb.IsMorphism n (χ a b positive t t') 1) :
    SameTotal MarkedWeb.varDegree MarkedWeb.varDegree ((n : ℤ) + 1)
      (listFamily (factors k D' χ)) (listFamily (factors k D χ)) := by
  have hp : IsTanglePath [] (B ++ zigzagLayers left p q z ++ C) [] := hD' ▸ D'.2
  obtain ⟨u, hu, -⟩ := IsTanglePath.exists_of_append hp
  obtain ⟨v, hv, hu'⟩ := IsTanglePath.exists_of_append hu
  have hv' : v = p ++ z :: q := by
    cases left <;> simp [zigzagLayers, IsPath, Layer.dom, Piece.dom, Piece.cup] at hu' <;>
      exact hu'.1
  subst hv'
  have hwB := wordAt_length hv
  have low : ∀ i ≤ B.length, wordAt [] D'.1 i = wordAt [] D.1 i := fun i hi => by
    rw [hD', hD, List.append_assoc, wordAt_append_left _ _ _ _ hi, wordAt_append_left _ _ _ _ hi]
  have high : ∀ i, wordAt [] D'.1 (B.length + 2 + i) = wordAt [] D.1 (B.length + i) := fun i => by
    rw [hD', hD, List.append_assoc, Nat.add_assoc, wordAt_append_right, wordAt_append_right, hwB,
      Nat.add_comm 2]
    cases left <;>
      simp [zigzagLayers, wordAt, Layer.cod, Piece.cod, Piece.cup, Piece.cap, List.append_assoc]
  have w₀ : wordAt [] D.1 B.length = p ++ z :: q := by
    rw [hD, wordAt_append_left _ _ _ _ le_rfl, hwB]
  have m₁ : wordAt [] D'.1 (B.length + 1) = p ++ z :: z.reverse :: z :: q := by
    rw [hD', List.append_assoc, wordAt_append_right, hwB]
    cases left <;>
      simp [zigzagLayers, wordAt, Layer.cod, Piece.cod, Piece.cup, List.append_assoc]
  have m₂ : wordAt [] D'.1 (B.length + 2) = p ++ z :: q := (high 0).trans w₀
  have hlen : D'.1.length = B.length + 2 + C.length ∧ D.1.length = B.length + C.length := by
    rw [hD', hD]
    cases left <;> simp [zigzagLayers] <;> omega
  refine sameTotal_factors (L₀ := zigzagArcs left B.length p q z)
    (R₀ := rawArcs 0 B ++ rawArcs (B.length + 2) C)
    (f := unzigMark B.length p.length)
    (g := fun c => if c.1 ≤ B.length then c else (c.1 + 2, c.2)) ?_ χ hχ
  have hB := rawArcs_map (unzigMark B.length p.length) B 0 0 fun m hm j => by
    simp [unzigMark, hm]
  have hC := rawArcs_map (unzigMark B.length p.length) C (B.length + 2) B.length
    fun m _ j => by
      simp [unzigMark, show ¬B.length + 2 + m ≤ B.length by omega,
        show B.length + 2 + m - 2 = B.length + m by omega]
  obtain ⟨hz, hz'⟩ := rawArcs_zigzag left B.length p q z
  have hl2 : (zigzagLayers left p q z).length = 2 := by cases left <;> rfl
  constructor
  · intro v
    obtain ⟨u, hu, hu'⟩ := exists_markCoord D (i := (unzigMark B.length p.length
        (markCoord D' v)).1) (j := (unzigMark B.length p.length (markCoord D' v)).2)
      (c := pointColour D' v) (by
        have : (markCoord D' v).1 ≤ D'.1.length := Nat.le_of_lt_succ v.1.isLt
        simp only [unzigMark]
        split_ifs <;> (try simp only) <;> omega)
      (colour_unzigMark low high w₀ m₁ (colour_markCoord D' v))
    exact ⟨u, hu, hu'⟩
  · intro u
    have hu : (markCoord D u).1 ≤ D.1.length := Nat.le_of_lt_succ u.1.isLt
    have hc := colour_markCoord D u
    by_cases hle : (markCoord D u).1 ≤ B.length
    · obtain ⟨v, hv, -⟩ := exists_markCoord D' (i := (markCoord D u).1) (j := (markCoord D u).2)
        (by omega) (by rw [low _ hle]; exact hc)
      exact ⟨v, by simp [hv, hle], by simp [unzigMark, hle]⟩
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show B.length ≤ (markCoord D u).1 by omega)
      obtain ⟨v, hv, -⟩ := exists_markCoord D' (i := (markCoord D u).1 + 2)
        (j := (markCoord D u).2) (by omega) (by
          rw [show (markCoord D u).1 + 2 = B.length + 2 + m by omega, high, ← hm]
          exact hc)
      refine ⟨v, by simp [hv, hle], ?_⟩
      simp [unzigMark, hle, show ¬(markCoord D u).1 + 2 ≤ B.length by omega,
        show B.length + 2 ≤ (markCoord D u).1 + 2 by omega]
  · rw [hD', (rawArcs_append 0 _ C).1, (rawArcs_append 0 B _).1, List.length_append, hl2,
      Nat.zero_add, Nat.zero_add]
    refine ((hz.append_left _).append_right _).trans ?_
    refine List.perm_iff_count.2 fun t => ?_
    simp only [List.count_append]
    omega
  · rw [List.map_append, hB.1, hC.1, hD, (rawArcs_append 0 B _).1, Nat.zero_add]
  · rw [hD', (rawArcs_append 0 _ C).2, (rawArcs_append 0 B _).2, List.length_append, hl2,
      Nat.zero_add, Nat.zero_add, hz', List.append_nil, List.map_append, hB.2, hC.2, hD,
      (rawArcs_append 0 B _).2, Nat.zero_add]
  · exact fun A hA => (mem_zigzagArcs hA).2.2
  · exact fun A hA => (mem_zigzagArcs hA).2.1
  · exact pairwise_zigzagArcs left B.length p q z
  · intro v
    have hc := colour_markCoord D' v
    by_cases hmid : (markCoord D' v).1 = B.length + 1 ∨ (markCoord D' v).1 = B.length + 2
    · obtain ⟨A, hA, hA'⟩ := exists_zigzagArcs left B.length p q z
        (i := (markCoord D' v).1) (j := (markCoord D' v).2) (by
        obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 hc
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hy
        rcases hmid with e | e <;> simp only [e, m₁, m₂] at hlt <;> simp at hlt <;> omega)
      exact Or.inl (List.mem_map.2 ⟨A, hA, hA'⟩)
    · refine Or.inr ?_
      simp only [unzigMark]
      split_ifs <;> simp only [Prod.ext_iff, and_true] <;> omega
  · intro u hu
    obtain ⟨A, hA, e⟩ := List.mem_map.1 hu
    have hA' := (mem_zigzagArcs hA).1
    rw [e] at hA'
    split_ifs at hA' with hle
    · omega
    · simp only at hA'
      omega

end FoamCat.ColouredKR
