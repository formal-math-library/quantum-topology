import Canon.Lemmas.KhovanovRozansky.ClosedGraphSequence
import Canon.Lemmas.KhovanovRozansky.VertexKoszul

/-!
# The closed graph at a vertex of a cube of resolutions

At a vertex of the cube of resolutions of a diagram every crossing `c`, with its four marks
`x c 0`, `x c 1`, `x c 2`, `x c 3`, is replaced by a wide edge or by two arcs, from `x c 3` to
`x c 0` and from `x c 2` to `x c 1`.  This file lists the wide edges and the arcs of the graph so
obtained (`KhovanovRozansky.vertexWide`, `KhovanovRozansky.vertexArcs`) and compares the pairs
of the factorizations of the crossings, crossing by crossing, with the Koszul pairs of the graph
(`KhovanovRozansky.perm_flatMap_crossingPair_koszulPairs`).  For `n = 2` and the flags that
choose a quadric at the closing pieces, the degrees of the selected basis elements add up to a
number that only depends on the signs of the crossings, the vertex and the number of circles
(`KhovanovRozansky.sum_crossingGenDeg_two`).
-/

open MvPolynomial MatrixFactorization MatrixFactorization.GradedFactorization

namespace KhovanovRozansky

variable {M : Type} {n : ℕ}

/-- Splitting a list by a test and concatenating the images of the two parts gives, up to the
order, the concatenation of the images of all its elements. -/
theorem perm_flatMap_filter {α γ : Type*} (l : List α) (W : α → Bool) (f : α → List γ) :
    ((l.filter W).flatMap f ++ (l.filter fun a => !W a).flatMap f).Perm (l.flatMap f) := by
  rw [← List.flatMap_append]
  exact (List.filter_append_perm W l).flatMap_right f

/-- The wide edges of the graph at a vertex: one at each crossing where `W` holds, with the four
marks of the crossing. -/
def vertexWide (x : Fin n → Fin 4 → M) (W : Fin n → Bool) : List (Fin 4 → M) :=
  ((List.finRange n).filter W).map x

/-- The arcs of the graph at a vertex: at each crossing where `W` does not hold, an arc from the
fourth mark to the first and an arc from the third mark to the second. -/
def vertexArcs (x : Fin n → Fin 4 → M) (W : Fin n → Bool) : List (M × M) :=
  ((List.finRange n).filter fun c => !W c).flatMap fun c => [(x c 0, x c 3), (x c 1, x c 2)]

/-- The pieces of the graph at a vertex end at the first two marks of the crossings. -/
theorem perm_headMarks_vertex (x : Fin n → Fin 4 → M) (W : Fin n → Bool) :
    (headMarks (vertexWide x W) (vertexArcs x W)).Perm
      ((List.finRange n).flatMap fun c => [x c 0, x c 1]) := by
  have e : headMarks (vertexWide x W) (vertexArcs x W)
      = ((List.finRange n).filter W).flatMap (fun c => [x c 0, x c 1]) ++
        ((List.finRange n).filter fun c => !W c).flatMap (fun c => [x c 0, x c 1]) := by
    rw [headMarks, vertexWide, vertexArcs, List.flatMap_map, List.map_flatMap]
    rfl
  rw [e]
  exact perm_flatMap_filter _ _ _

/-- The pieces of the graph at a vertex start at the last two marks of the crossings. -/
theorem perm_tailMarks_vertex (x : Fin n → Fin 4 → M) (W : Fin n → Bool) :
    (tailMarks (vertexWide x W) (vertexArcs x W)).Perm
      ((List.finRange n).flatMap fun c => [x c 3, x c 2]) := by
  have e : tailMarks (vertexWide x W) (vertexArcs x W)
      = ((List.finRange n).filter W).flatMap (fun c => [x c 3, x c 2]) ++
        ((List.finRange n).filter fun c => !W c).flatMap (fun c => [x c 3, x c 2]) := by
    rw [tailMarks, vertexWide, vertexArcs, List.flatMap_map, List.map_flatMap]
    rfl
  rw [e]
  exact perm_flatMap_filter _ _ _

/-- The pairs of the factorizations of the resolutions of the crossings at a vertex, listed
crossing by crossing, are up to the order the Koszul pairs of the graph at the vertex; the flags
of a crossing are those of its wide edge, or those of its two arcs. -/
theorem perm_flatMap_crossingPair_koszulPairs (N : ℕ) (x : Fin n → Fin 4 → M)
    (W : Fin n → Bool) (fA fB : (Fin 4 → M) → Bool) (fa : M × M → Bool) :
    ((List.finRange n).flatMap fun c =>
      [((crossingPair₁ N (x c 0) (x c 1) (x c 2) (x c 3) (W c)).1,
        (crossingPair₁ N (x c 0) (x c 1) (x c 2) (x c 3) (W c)).2,
        bif W c then fA (x c) else fa (x c 0, x c 3)),
       ((crossingPair₂ N (x c 0) (x c 1) (x c 2) (x c 3) (W c)).1,
        (crossingPair₂ N (x c 0) (x c 1) (x c 2) (x c 3) (W c)).2,
        bif W c then fB (x c) else fa (x c 1, x c 2))]).Perm
      (koszulPairs N (vertexWide x W) (vertexArcs x W) fA fB fa) := by
  refine (perm_flatMap_filter _ W _).symm.trans (List.Perm.of_eq ?_)
  unfold koszulPairs vertexWide vertexArcs
  rw [List.flatMap_map, List.map_flatMap]
  congr 1
  · refine List.flatMap_congr fun c hc => ?_
    have hW : W c = true := (List.mem_filter.1 hc).2
    simp only [hW, crossingPair₁, crossingPair₂, cond_true]
  · refine List.flatMap_congr fun c hc => ?_
    have hW : W c = false := by simpa using (List.mem_filter.1 hc).2
    simp only [hW, crossingPair₁, crossingPair₂, cond_false, List.map_cons, List.map_nil]

namespace ClosedGraph

variable (Γ : ClosedGraph M) {x : Fin n → Fin 4 → M} {W : Fin n → Bool}

/-- Two marks of the graph at a vertex are joined, when the wide edges are deleted, exactly when
they are the first two or the last two marks of a crossing with a wide edge, or the two ends of
an arc at a crossing without one. -/
theorem joined_iff_of_vertex (hw : Γ.wide = vertexWide x W) (ha : Γ.arcs = vertexArcs x W)
    (m m' : M) :
    Γ.Joined m m' ↔ ∃ c,
      (W c = true ∧ ((x c 0 = m ∧ x c 1 = m') ∨ (x c 2 = m ∧ x c 3 = m'))) ∨
      (W c = false ∧ ((x c 3 = m ∧ x c 0 = m') ∨ (x c 2 = m ∧ x c 1 = m'))) := by
  show ((m', m) ∈ Γ.arcs ∨ ∃ t ∈ Γ.wide, _) ↔ _
  rw [hw, ha]
  simp only [vertexArcs, vertexWide, List.mem_flatMap, List.mem_filter, List.mem_finRange,
    true_and, List.mem_map, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro (⟨c, hc, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨t, ⟨c, hc, rfl⟩, h⟩)
    · exact ⟨c, Or.inr ⟨hc, Or.inl ⟨h2.symm, h1.symm⟩⟩⟩
    · exact ⟨c, Or.inr ⟨hc, Or.inr ⟨h2.symm, h1.symm⟩⟩⟩
    · exact ⟨c, Or.inl ⟨hc, h⟩⟩
  · rintro ⟨c, ⟨hc, h⟩ | ⟨hc, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
    · exact Or.inr ⟨_, ⟨c, hc, rfl⟩, h⟩
    · exact Or.inl ⟨c, hc, Or.inl ⟨h2.symm, h1.symm⟩⟩
    · exact Or.inl ⟨c, hc, Or.inr ⟨h2.symm, h1.symm⟩⟩

/-- The number of circles left when the wide edges of the graph at a vertex are deleted is the
number of closing pieces, counted crossing by crossing. -/
theorem natCard_quot_joined_of_vertex (hw : Γ.wide = vertexWide x W)
    (ha : Γ.arcs = vertexArcs x W) :
    Nat.card (Quot Γ.Joined) = ((List.finRange n).map fun c =>
      bif W c then (bif Γ.isClosing (Sum.inl (x c)) then 1 else 0)
      else (bif Γ.isClosing (Sum.inr (x c 0, x c 3)) then 1 else 0)
        + (bif Γ.isClosing (Sum.inr (x c 1, x c 2)) then 1 else 0)).sum := by
  rw [← Γ.length_quadrics, Γ.length_quadrics_eq_length_filter]
  have hp : Γ.markedPieces.Perm ((List.finRange n).flatMap fun c =>
      bif W c then [(Sum.inl (x c) : (Fin 4 → M) ⊕ (M × M))]
      else [Sum.inr (x c 0, x c 3), Sum.inr (x c 1, x c 2)]) := by
    refine List.Perm.trans (List.Perm.of_eq ?_) (perm_flatMap_filter _ W _)
    unfold ClosedGraph.markedPieces
    rw [hw, ha, vertexWide, vertexArcs, List.map_map, List.map_flatMap, List.map_eq_flatMap]
    congr 1
    · refine List.flatMap_congr fun c hc => ?_
      have hW : W c = true := (List.mem_filter.1 hc).2
      simp [hW]
    · refine List.flatMap_congr fun c hc => ?_
      have hW : W c = false := by simpa using (List.mem_filter.1 hc).2
      simp [hW]
  rw [(hp.filter _).length_eq, List.filter_flatMap, List.length_flatMap]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  cases W c
  · cases h₁ : Γ.isClosing (Sum.inr (x c 0, x c 3)) <;>
      cases h₂ : Γ.isClosing (Sum.inr (x c 1, x c 2)) <;> simp [h₁, h₂]
  · cases h : Γ.isClosing (Sum.inl (x c)) <;> simp [h]

end ClosedGraph

/-- For `n = 2`, the degree of the basis element of a term of the complex of a crossing that is
selected by the closing flags: it is `-1` for a positive and `2` for a negative crossing, less
`1` for the term of index `1`, less the number of closing pieces at the crossing. -/
theorem crossingGenDeg_two_twoStepSel (p b a a₁ a₂ : Bool) :
    crossingGenDeg 2 p b
        (twoStepSel (bif (p == b) then a else a₁) (bif (p == b) then true else a₂))
      = (bif p then -1 else 2) - (bif b then 1 else 0)
        - ((bif (p == b) then (bif a then 1 else 0)
            else (bif a₁ then 1 else 0) + (bif a₂ then 1 else 0) : ℕ) : ℤ) := by
  cases p <;> cases b <;> cases a <;> cases a₁ <;> cases a₂ <;> rfl

/-- For `n = 2`, the degrees of the basis elements selected by the closing flags in the terms of
the complexes of the crossings at a vertex `s` add up to twice the number of negative crossings,
less the number of positive crossings, less the number of coordinates `1` of `s`, less the number
of closing pieces. -/
theorem sum_crossingGenDeg_two (pos s a a₁ a₂ : Fin n → Bool) :
    ∑ c, crossingGenDeg 2 (pos c) (s c)
        (twoStepSel (bif (pos c == s c) then a c else a₁ c)
          (bif (pos c == s c) then true else a₂ c))
      = 2 * ((Finset.univ.filter fun c => pos c = false).card : ℤ)
        - ((Finset.univ.filter fun c => pos c = true).card : ℤ)
        - ((Finset.univ.filter fun c => s c = true).card : ℤ)
        - ((((List.finRange n).map fun c =>
            bif (pos c == s c) then (bif a c then 1 else 0)
            else (bif a₁ c then 1 else 0) + (bif a₂ c then 1 else 0)).sum : ℕ) : ℤ) := by
  simp only [crossingGenDeg_two_twoStepSel, Finset.sum_sub_distrib]
  rw [← Fin.sum_univ_def, Nat.cast_sum]
  congr 1
  congr 1
  · rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    cases pos c <;> simp
  · rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    cases s c <;> simp

end KhovanovRozansky
