/-
Lemmas only: owners of the vertices off the curve with evenly many in each piece.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.Transfer

/-!
# Even owners

An owner of a vertex off the curve is a square sole free at it.  Tongues can take all vertices onto
the curve only after owners can be chosen so that the squares of every piece own evenly many
(`FloerLinks.Detection.HasEvenOwners`): then bits on the interior edges even out the squares.

## Main definitions

* `FloerLinks.Detection.HasEvenOwners`

## Main results

* `FloerLinks.Detection.HasEvenOwners.exists_shares`: owners with bits on interior edges.
-/

open Grid.Cubical Relation Finset

namespace FloerLinks.Detection

variable {ι : Type*} [Fintype ι]

open Classical in
/-- The vertices of the squares off the curve have owners, sole free squares, such that the
squares of every piece own evenly many. -/
def HasEvenOwners (S : Finset Vertex) (next : Equiv.Perm Vertex) (sq : ι → Square)
    (τ : ι → ℤˣ) : Prop :=
  ∃ own : Vertex → Option ι, (∀ v r, own v = some r → v ∉ S ∧ IsSoleFreeAt sq τ r v) ∧
    (∀ t v, v ∈ squareVertices (sq t) → v ∉ S → (own v).isSome) ∧
    ∀ t, Even (((univ.biUnion fun r => squareVertices (sq r)) \ S).filter fun v =>
      ∃ r, own v = some r ∧ ReflTransGen (IsPieceStep S next sq τ) t r).card

variable {S : Finset Vertex} {next : Equiv.Perm Vertex} {sq : ι → Square} {τ : ι → ℤˣ}

open Classical in
/-- **Owners and bits**: every square owns as many vertices, modulo `2`, as it has odd interior
edges. -/
theorem HasEvenOwners.exists_shares (h : HasEvenOwners S next sq τ) :
    ∃ (own : Vertex → Option ι) (b : Sym2 Vertex → ZMod 2),
      (∀ v r, own v = some r → v ∉ S ∧ IsSoleFreeAt sq τ r v) ∧
      (∀ t v, v ∈ squareVertices (sq t) → v ∉ S → (own v).isSome) ∧
      ∀ r, ((((univ.biUnion fun t => squareVertices (sq t)) \ S).filter
          fun v => own v = some r).card : ZMod 2) + ∑ e ∈ interiorSides S next sq τ r, b e = 0 := by
  obtain ⟨own, hown, hsome, heven⟩ := h
  obtain ⟨b, hb⟩ := exists_tongueShares (next := next) own heven
  exact ⟨own, b, hown, hsome, hb⟩

end FloerLinks.Detection
