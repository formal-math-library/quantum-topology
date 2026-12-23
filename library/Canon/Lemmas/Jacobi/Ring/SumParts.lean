/-
Assembled diagrams as lists of placed pieces.
-/
import Canon.Lemmas.Jacobi.Ring.SumLine

/-!
# Lists of placed pieces

A map of the vertices and legs of a list of pieces into named ones is the same as a list of pieces
each with such a map.  It carries the edges of the union to the edges of a diagram exactly when
each map does.

## Main definitions

* `Jacobi.ThinRing.PlacedPiece`: a piece with maps of its vertices and legs.
* `Jacobi.ThinRing.partsEquiv`: the correspondence.
* `Jacobi.ThinRing.IsPart`: a map that carries edges to edges.

## Main result

* `Jacobi.ThinRing.isPart_partsEquiv`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Jacobi.ThinRing

open Strands TangleDiagram Diagram

variable {n t s : ℕ}

/-- A piece with names in a diagram for its vertices and legs. -/
structure PlacedPiece (n t s : ℕ) where
  /-- The piece. -/
  piece : Piece n
  /-- The names of its trivalent vertices. -/
  vertex : Fin piece.t → Fin t
  /-- The names of its legs. -/
  leg : Fin (piece.s + 1) → Fin s

/-- The maps of vertices and legs carry the edges of a diagram to edges of the other. -/
def IsPart {V L W M : Type*} (D : Diagram W M) (E : Diagram V L) (f : V → W) (g : L → M) : Prop :=
  ∀ h : HalfEdge V L, D.pair (Sum.map (Prod.map f id) g h) = Sum.map (Prod.map f id) g (E.pair h)

/-- Maps on a union carry edges to edges exactly when both restrictions do. -/
theorem isPart_sum_iff {V L V' L' W M : Type*} {D : Diagram W M} {E : Diagram V L}
    {E' : Diagram V' L'} {f : V ⊕ V' → W} {g : L ⊕ L' → M} :
    IsPart D (E.sum E') f g ↔
      IsPart D E (f ∘ Sum.inl) (g ∘ Sum.inl) ∧ IsPart D E' (f ∘ Sum.inr) (g ∘ Sum.inr) := by
  unfold IsPart
  rw [← (sumEquiv V V' L L').forall_congr_right, Sum.forall]
  refine and_congr (forall_congr' fun h => ?_) (forall_congr' fun h => ?_)
  · rw [sum_pair_inl]
    rcases h with ⟨v, i⟩ | l <;> rcases hp : E.pair _ with ⟨v', i'⟩ | l' <;> rfl
  · rw [sum_pair_inr]
    rcases h with ⟨v, i⟩ | l <;> rcases hp : E'.pair _ with ⟨v', i'⟩ | l' <;> rfl

/-- A list of pieces with one map of all vertices and one of all legs. -/
abbrev MappedList (n t s : ℕ) : Type :=
  Σ Q : List (Piece n), ((pieceLine Q).V → Fin t) × ((pieceLine Q).L → Fin s)

/-- A placed piece before a mapped list. -/
def consMapped (p : PlacedPiece n t s) (x : MappedList n t s) : MappedList n t s :=
  ⟨p.piece :: x.1, (Sum.elim p.vertex x.2.1, Sum.elim p.leg x.2.2)⟩

/-- The mapped list of placed pieces. -/
def joinParts : List (PlacedPiece n t s) → MappedList n t s
  | [] => ⟨[], (fun v => Empty.elim v, fun l => Empty.elim l)⟩
  | p :: ps => consMapped p (joinParts ps)

/-- The placed pieces of a mapped list. -/
def splitParts : (Q : List (Piece n)) → ((pieceLine Q).V → Fin t) → ((pieceLine Q).L → Fin s) →
    List (PlacedPiece n t s)
  | [], _, _ => []
  | P :: Q, f, g => ⟨P, f ∘ Sum.inl, g ∘ Sum.inl⟩ :: splitParts Q (f ∘ Sum.inr) (g ∘ Sum.inr)

theorem joinParts_splitParts : ∀ (Q : List (Piece n)) (f : (pieceLine Q).V → Fin t)
    (g : (pieceLine Q).L → Fin s), joinParts (splitParts Q f g) = ⟨Q, (f, g)⟩
  | [], f, g => congrArg (Sigma.mk _) (Prod.ext (funext fun v => Empty.elim v)
      (funext fun l => Empty.elim l))
  | P :: Q, f, g => by
    rw [splitParts, joinParts, joinParts_splitParts Q]
    exact congrArg (Sigma.mk _) (Prod.ext (funext fun v => by rcases v with v | v <;> rfl)
      (funext fun l => by rcases l with l | l <;> rfl))

/-- A list of placed pieces is a list of pieces with one map of all vertices and legs. -/
def partsEquiv : List (PlacedPiece n t s) ≃ MappedList n t s where
  toFun := joinParts
  invFun x := splitParts x.1 x.2.1 x.2.2
  left_inv ps := by
    induction ps with
    | nil => rfl
    | cons p ps ih => exact congrArg (List.cons p) ih
  right_inv x := joinParts_splitParts x.1 x.2.1 x.2.2

/-- The pieces of the mapped list. -/
theorem fst_partsEquiv (ps : List (PlacedPiece n t s)) :
    (partsEquiv ps).1 = ps.map PlacedPiece.piece := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (List.cons p.piece) ih

/-- The joined maps carry edges to edges exactly when those of all placed pieces do. -/
theorem isPart_partsEquiv (D : Diagram (Fin t) (Fin s)) : ∀ ps : List (PlacedPiece n t s),
    IsPart D (pieceLine (partsEquiv ps).1).graph (partsEquiv ps).2.1 (partsEquiv ps).2.2 ↔
      ∀ p ∈ ps, IsPart D p.piece.graph p.vertex p.leg
  | [] => ⟨fun _ _ hp => absurd hp List.not_mem_nil, fun _ h => by
      rcases h with ⟨v, _⟩ | l <;> exact Empty.elim ‹_›⟩
  | p :: ps => by
    rw [List.forall_mem_cons, ← isPart_partsEquiv D ps]
    exact isPart_sum_iff

/-- The names of the vertices and legs of the joined maps. -/
theorem range_partsEquiv : ∀ ps : List (PlacedPiece n t s),
    Set.range (partsEquiv ps).2.1 = ⋃ p ∈ ps, Set.range p.vertex ∧
      Set.range (partsEquiv ps).2.2 = ⋃ p ∈ ps, Set.range p.leg
  | [] => by
    have h1 : IsEmpty (pieceLine (partsEquiv ([] : List (PlacedPiece n t s))).1).V :=
      inferInstanceAs (IsEmpty Empty)
    have h2 : IsEmpty (pieceLine (partsEquiv ([] : List (PlacedPiece n t s))).1).L :=
      inferInstanceAs (IsEmpty Empty)
    simp [Set.range_eq_empty]
  | p :: ps => by
    obtain ⟨h1, h2⟩ := range_partsEquiv ps
    refine ⟨(Set.Sum.elim_range _ _).trans ?_, (Set.Sum.elim_range _ _).trans ?_⟩
    · simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left, ← h1]
      rfl
    · simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left, ← h2]
      rfl

/-- The joined map of vertices is injective when those of the placed pieces are and their ranges
are disjoint. -/
theorem injective_partsEquiv : ∀ ps : List (PlacedPiece n t s),
    (∀ p ∈ ps, Function.Injective p.vertex ∧ Function.Injective p.leg) →
    ps.Pairwise (fun p q => Disjoint (Set.range p.vertex) (Set.range q.vertex) ∧
      Disjoint (Set.range p.leg) (Set.range q.leg)) →
    Function.Injective (partsEquiv ps).2.1 ∧ Function.Injective (partsEquiv ps).2.2
  | [], _, _ => ⟨fun v => Empty.elim v, fun l => Empty.elim l⟩
  | p :: ps, hinj, hdis => by
    rw [List.forall_mem_cons] at hinj
    rw [List.pairwise_cons] at hdis
    obtain ⟨h1, h2⟩ := injective_partsEquiv ps hinj.2 hdis.2
    refine ⟨hinj.1.1.sumElim h1 fun a b e => ?_, hinj.1.2.sumElim h2 fun a b e => ?_⟩
    · have hb : (partsEquiv ps).2.1 b ∈ ⋃ q ∈ ps, Set.range q.vertex :=
        (range_partsEquiv ps).1 ▸ Set.mem_range_self b
      simp only [Set.mem_iUnion] at hb
      obtain ⟨q, hq, hqb⟩ := hb
      exact Set.disjoint_left.mp (hdis.1 q hq).1 ⟨a, e⟩ hqb
    · have hb : (partsEquiv ps).2.2 b ∈ ⋃ q ∈ ps, Set.range q.leg :=
        (range_partsEquiv ps).2 ▸ Set.mem_range_self b
      simp only [Set.mem_iUnion] at hb
      obtain ⟨q, hq, hqb⟩ := hb
      exact Set.disjoint_left.mp (hdis.1 q hq).2 ⟨a, e⟩ hqb

end Jacobi.ThinRing

end
