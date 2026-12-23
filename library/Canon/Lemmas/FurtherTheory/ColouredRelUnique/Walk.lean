/-
Walks of a curve through the cells of a banded graph.
-/
import Canon.Skein.StripGraph

/-!
# Gate walks

A band of a tangle state crosses the gates, the ends of the strips, at finitely many times and
runs between them in the open cells.  `FurtherTheory.ColouredRelUnique.IsGateWalk` records this
itinerary of a core; two matched tangle states have the same one.

## Main definitions

* `FurtherTheory.ColouredRelUnique.openCell`, `FurtherTheory.ColouredRelUnique.Turns`,
  `FurtherTheory.ColouredRelUnique.IsGateWalk`.
-/

open Set

noncomputable section

namespace FurtherTheory.ColouredRelUnique

open Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {nV nE : ℕ}

/-- The open disc of a vertex or the open strip of an edge. -/
abbrev openCell (G : StripGraph F nV nE) (c : Fin nV ⊕ Fin nE) : Set F :=
  interior (c.elim G.disc fun e => G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1))

/-- The point `x` is a marked point between the cells `c` and `c'`: an end of a strand on the edge
of one of them, the other being the disc of the vertex there, which is not a point. -/
def Turns (G : StripGraph F nV nE) (colour : Fin nE → ℕ) (c c' : Fin nV ⊕ Fin nE) (x : F) :
    Prop :=
  ∃ e b k, x = G.endPoint colour e b k ∧ (G.halfEdges (G.ends e b)).card ≠ 1 ∧
    (c = .inr e ∧ c' = .inl (G.ends e b) ∨ c = .inl (G.ends e b) ∧ c' = .inr e)

/-- The curve `γ` on `[0, 1]` meets marked points at the times `t` and runs between them in the
open cells `cell`, changing the cell at each inner time. -/
structure IsGateWalk (G : StripGraph F nV nE) (colour : Fin nE → ℕ) {N : ℕ}
    (t : Fin (N + 1) → ℝ) (cell : Fin N → Fin nV ⊕ Fin nE) (γ : ℝ → F) : Prop where
  /-- The times increase. -/
  strictMono : StrictMono t
  /-- The first time. -/
  zero : t 0 = 0
  /-- The last time. -/
  last : t (Fin.last N) = 1
  /-- At the times the curve is at marked points. -/
  gate : ∀ k, ∃ e b i, γ (t k) = G.endPoint colour e b i
  /-- Between them it runs in the open cells. -/
  mem : ∀ k : Fin N, ∀ s ∈ Ioo (t k.castSucc) (t k.succ), γ s ∈ openCell G (cell k)
  /-- At an inner time it passes from a cell to the next. -/
  turn : ∀ k k' : Fin N, (k : ℕ) + 1 = k' → Turns G colour (cell k) (cell k') (γ (t k'.castSucc))

end FurtherTheory.ColouredRelUnique
