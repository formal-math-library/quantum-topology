import Canon.Jacobi.TangleDiagram
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.FinCases

/-!
# Small Jacobi diagrams

The strut, the tripod and the chord diagrams with two chords, as diagrams with one site, and two
struts with legs of three colours. They serve as examples of diagrams and as test objects for the
spaces of diagrams.
-/

namespace Jacobi

namespace SmallDiagram

/-- The strut: one edge joining two legs, seen as an open diagram or as a chord. -/
def strut : TangleDiagram Unit where
  V := Empty
  L := Fin 2
  graph :=
    { pair := Equiv.sumCongr (Equiv.refl _) (Equiv.swap 0 1)
      pair_pair := by rintro (⟨v, _⟩ | l) <;> simp
      pair_ne := by
        rintro (⟨v, _⟩ | l)
        · exact v.elim
        · fin_cases l <;> simp }
  legs := fun _ => [0, 1]
  legs_nodup := fun _ => by decide
  legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
  legs_cover := fun l => ⟨(), by fin_cases l <;> simp⟩
  linked_leg := fun v => v.elim

/-- The tripod: one trivalent vertex whose half-edge in slot `i` is joined to the leg `i`. -/
def tripod : TangleDiagram Unit where
  V := Unit
  L := Fin 3
  graph :=
    { pair := (Equiv.sumCongr (Equiv.punitProd (Fin 3)) (Equiv.punitProd (Fin 3)).symm).trans
        (Equiv.sumComm _ _)
      pair_pair := by rintro (⟨v, i⟩ | l) <;> rfl
      pair_ne := by rintro (⟨v, i⟩ | l) <;> simp }
  legs := fun _ => [0, 1, 2]
  legs_nodup := fun _ => by decide
  legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
  legs_cover := fun l => ⟨(), by fin_cases l <;> simp⟩
  linked_leg := fun v => ⟨0, Relation.ReflTransGen.single ⟨Sum.inl (v, 0), rfl, rfl⟩⟩

/-- The chord diagram with two chords whose legs are exchanged by the involution `σ`, the four
legs being met in the order `0, 1, 2, 3` along the skeleton. -/
def chords (σ : Equiv.Perm (Fin 4)) (h : ∀ l, σ (σ l) = l) (h' : ∀ l, σ l ≠ l) :
    TangleDiagram Unit where
  V := Empty
  L := Fin 4
  graph :=
    { pair := Equiv.sumCongr (Equiv.refl _) σ
      pair_pair := by rintro (⟨v, _⟩ | l) <;> simp [h]
      pair_ne := by
        rintro (⟨v, _⟩ | l)
        · exact v.elim
        · simpa using h' l }
  legs := fun _ => [0, 1, 2, 3]
  legs_nodup := fun _ => by decide
  legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
  legs_cover := fun l => ⟨(), by fin_cases l <;> simp⟩
  linked_leg := fun v => v.elim

/-- Two chords side by side: `0 — 1` and `2 — 3`. -/
def parallelChords : TangleDiagram Unit :=
  chords (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide) (by decide)

/-- Two crossing chords: `0 — 2` and `1 — 3`. -/
def crossedChords : TangleDiagram Unit :=
  chords (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide)

/-- Two nested chords: `0 — 3` and `1 — 2`. -/
def nestedChords : TangleDiagram Unit :=
  chords (Equiv.swap 0 3 * Equiv.swap 1 2) (by decide) (by decide)

/-- Two struts with legs of three colours: the strut `0 — 2` joins the colours `0` and `1`, the
strut `1 — 3` joins the colours `0` and `2`. -/
def twoStruts : TangleDiagram (Fin 3) where
  V := Empty
  L := Fin 4
  graph := crossedChords.graph
  legs := ![[0, 1], [2], [3]]
  legs_nodup := by decide
  legs_disjoint := by
    have h : ∀ (s t : Fin 3), s ≠ t → ∀ a : Fin 4,
        a ∈ (![[0, 1], [2], [3]] : Fin 3 → List (Fin 4)) s →
          a ∈ (![[0, 1], [2], [3]] : Fin 3 → List (Fin 4)) t → False := by decide
    exact fun s t hst a ha hb => h s t hst a ha hb
  legs_cover := by decide
  linked_leg := fun v => v.elim

end SmallDiagram

end Jacobi
