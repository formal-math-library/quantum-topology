import Canon.Lemmas.Jacobi.Linked
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-!
# Small graphs with numbered vertices

Uni-trivalent graphs with trivalent vertices `0, …, m - 1` and legs `0, …, n - 1`: the graph
without vertices, the graphs made of chords, the tripods, the lollipops and two graphs with a
component that has no leg. They serve as test objects for the diagrams on a circle, where the
legs are numbered along the circle.
-/

namespace Jacobi

namespace CircleGraph

open Diagram

/-- The graph whose edges are given by an involution without fixed points of the half-edges. -/
def ofFun {m n : ℕ} (p : HalfEdge (Fin m) (Fin n) → HalfEdge (Fin m) (Fin n))
    (h : ∀ x, p (p x) = x) (h' : ∀ x, p x ≠ x) : Diagram (Fin m) (Fin n) where
  pair := ⟨p, p, h, h⟩
  pair_pair := h
  pair_ne := h'

/-- The pairing of the graph `ofFun p h h'` is the involution `p`. -/
@[simp]
theorem ofFun_pair {m n : ℕ} (p : HalfEdge (Fin m) (Fin n) → HalfEdge (Fin m) (Fin n))
    (h : ∀ x, p (p x) = x) (h' : ∀ x, p x ≠ x) (x : HalfEdge (Fin m) (Fin n)) :
    (ofFun p h h').pair x = p x := rfl

/-- The graph without vertices. -/
def empty : Diagram (Fin 0) (Fin 0) :=
  ofFun id (fun _ => rfl) (fun x => by rcases x with ⟨v, _⟩ | l <;> [exact v.elim0; exact l.elim0])

/-- The graph made of chords: no trivalent vertex, and the leg `l` joined to the leg `σ l`, for an
involution `σ` without fixed points. -/
def chords {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : ∀ l, σ (σ l) = l) (h' : ∀ l, σ l ≠ l) :
    Diagram (Fin 0) (Fin n) where
  pair := Equiv.sumCongr (Equiv.refl _) σ
  pair_pair := by rintro (⟨v, _⟩ | l) <;> simp [h]
  pair_ne := by
    rintro (⟨v, _⟩ | l)
    · exact v.elim0
    · simpa using h' l

/-- In the graph `chords σ h h'` the leg `l` is joined to the leg `σ l`. -/
@[simp]
theorem chords_pair_inr {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : ∀ l, σ (σ l) = l)
    (h' : ∀ l, σ l ≠ l) (l : Fin n) : (chords σ h h').pair (Sum.inr l) = Sum.inr (σ l) := rfl

/-- One chord. -/
def chord : Diagram (Fin 0) (Fin 2) :=
  chords (Equiv.swap 0 1) (by decide) (by decide)

/-- Two chords side by side: `0 — 1` and `2 — 3`. -/
def parallelChords : Diagram (Fin 0) (Fin 4) :=
  chords (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide) (by decide)

/-- Two crossing chords: `0 — 2` and `1 — 3`. -/
def crossedChords : Diagram (Fin 0) (Fin 4) :=
  chords (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide)

/-- Two nested chords: `0 — 3` and `1 — 2`. -/
def nestedChords : Diagram (Fin 0) (Fin 4) :=
  chords (Equiv.swap 0 3 * Equiv.swap 1 2) (by decide) (by decide)

/-- The pairing of the tripod in which the half-edge in slot `i` is joined to the leg `τ i`. -/
def tripodPair (τ : Equiv.Perm (Fin 3)) : HalfEdge (Fin 1) (Fin 3) → HalfEdge (Fin 1) (Fin 3)
  | Sum.inl (_, i) => Sum.inr (τ i)
  | Sum.inr l => Sum.inl (0, τ.symm l)

/-- The tripod in which the half-edge in slot `i` of the trivalent vertex is joined to the leg
`τ i`, for a permutation `τ` of three letters. -/
def tripodOf (τ : Equiv.Perm (Fin 3)) : Diagram (Fin 1) (Fin 3) :=
  ofFun (tripodPair τ)
    (by
      rintro (⟨v, i⟩ | l)
      · simp [tripodPair, Subsingleton.elim v 0]
      · simp [tripodPair])
    (by rintro (⟨v, i⟩ | l) <;> simp [tripodPair])

/-- In the tripod `tripodOf τ` the half-edge in slot `i` of the trivalent vertex is joined to the
leg `τ i`. -/
@[simp]
theorem tripodOf_pair_inl (τ : Equiv.Perm (Fin 3)) (v : Fin 1) (i : Fin 3) :
    (tripodOf τ).pair (Sum.inl (v, i)) = Sum.inr (τ i) := rfl

/-- In the tripod `tripodOf τ` the leg `l` is joined to the half-edge in slot `τ.symm l` of the
trivalent vertex. -/
@[simp]
theorem tripodOf_pair_inr (τ : Equiv.Perm (Fin 3)) (l : Fin 3) :
    (tripodOf τ).pair (Sum.inr l) = Sum.inl (0, τ.symm l) := rfl

/-- The tripod: one trivalent vertex whose half-edge in slot `i` is joined to the leg `i`. -/
def tripod : Diagram (Fin 1) (Fin 3) :=
  tripodOf 1

/-- The mirror image of the tripod: the half-edges in the slots `0`, `1`, `2` are joined to the
legs `0`, `2`, `1`. -/
def mirrorTripod : Diagram (Fin 1) (Fin 3) :=
  tripodOf (Equiv.swap 1 2)

/-- The trivalent vertex of a tripod is joined to each leg. -/
theorem tripodOf_linked (τ : Equiv.Perm (Fin 3)) (v : Fin 1) :
    ∃ l : Fin 3, (tripodOf τ).Linked (Sum.inl v) (Sum.inr l) :=
  ⟨τ 0, Relation.ReflTransGen.single ⟨Sum.inl (v, 0), rfl, rfl⟩⟩

/-- The pairing of the lollipop whose leg is joined to the slot `j`. -/
def lollipopPair (j : Fin 3) : HalfEdge (Fin 1) (Fin 1) → HalfEdge (Fin 1) (Fin 1)
  | Sum.inl (_, i) => if i = j then Sum.inr 0 else Sum.inl (0, j + j - i)
  | Sum.inr _ => Sum.inl (0, j)

/-- The lollipop: one trivalent vertex and one leg, joined to the half-edge in slot `j`; the
other two half-edges of the vertex form a loop. -/
def lollipop (j : Fin 3) : Diagram (Fin 1) (Fin 1) :=
  ofFun (lollipopPair j)
    (by
      have h : ∀ (j : Fin 3) (x : HalfEdge (Fin 1) (Fin 1)),
          lollipopPair j (lollipopPair j x) = x := by decide
      exact h j)
    (by
      have h : ∀ (j : Fin 3) (x : HalfEdge (Fin 1) (Fin 1)), lollipopPair j x ≠ x := by decide
      exact h j)

/-- The trivalent vertex of a lollipop is joined to its leg. -/
theorem lollipop_linked (j : Fin 3) (v : Fin 1) :
    ∃ l : Fin 1, (lollipop j).Linked (Sum.inl v) (Sum.inr l) :=
  ⟨0, Relation.ReflTransGen.single ⟨Sum.inl (v, j), rfl, by simp [lollipop, lollipopPair]; rfl⟩⟩

/-- The theta graph: two trivalent vertices joined by three edges, and no leg. -/
def theta : Diagram (Fin 2) (Fin 0) where
  pair := Equiv.sumCongr (Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl _)) (Equiv.refl _)
  pair_pair := by rintro (⟨v, i⟩ | l) <;> simp
  pair_ne := by
    rintro (⟨v, i⟩ | l)
    · fin_cases v <;> simp
    · exact l.elim0

/-- A chord and a theta graph side by side: the two trivalent vertices are joined to each other
by three edges and the two legs by a chord. -/
def thetaChord : Diagram (Fin 2) (Fin 2) where
  pair := Equiv.sumCongr (Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl _)) (Equiv.swap 0 1)
  pair_pair := by rintro (⟨v, i⟩ | l) <;> simp
  pair_ne := by
    rintro (⟨v, i⟩ | l)
    · fin_cases v <;> simp
    · fin_cases l <;> simp

/-- In the graph made of a chord and a theta graph, no trivalent vertex is joined to a leg by a
chain of edges. -/
theorem thetaChord_not_linked (v : Fin 2) (l : Fin 2) :
    ¬ thetaChord.Linked (Sum.inl v) (Sum.inr l) := by
  have key : ∀ a b : Fin 2 ⊕ Fin 2, thetaChord.Linked a b → a.isLeft = b.isLeft := by
    intro a b h
    induction h with
    | refl => rfl
    | tail _ hbc ih =>
      obtain ⟨x, rfl, rfl⟩ := hbc
      rw [ih]
      rcases x with ⟨w, i⟩ | k <;> rfl
  intro h
  exact absurd (key _ _ h) (by simp)

end CircleGraph

end Jacobi
