import Canon.Jacobi.Union
import Mathlib.Tactic.FinCases

/-!
# Small open Jacobi diagrams

Graphs on the standard sets of vertices and legs, used as examples and as test objects for the
spaces of open diagrams: graphs made of struts, the theta graph as a graph with no legs, and the
empty graph.
-/

namespace Jacobi

namespace OpenGraph

/-- The graph without trivalent vertices in which the leg `l` is joined to the leg `σ l`, for an
involution `σ` of the legs without fixed points: a disjoint union of struts. -/
def struts {m : ℕ} (σ : Equiv.Perm (Fin m)) (h : ∀ l, σ (σ l) = l) (h' : ∀ l, σ l ≠ l) :
    Diagram (Fin 0) (Fin m) where
  pair := Equiv.sumCongr (Equiv.refl _) σ
  pair_pair := by rintro (⟨v, _⟩ | l) <;> simp [h]
  pair_ne := by
    rintro (⟨v, _⟩ | l)
    · exact v.elim0
    · simpa using h' l

/-- The strut: one edge joining two legs. -/
def strut : Diagram (Fin 0) (Fin 2) := struts (Equiv.swap 0 1) (by decide) (by decide)

/-- The theta graph as a graph with no legs: two trivalent vertices joined by three edges. -/
def theta : Diagram (Fin 2) (Fin 0) := Diagram.theta.relabelLegs finZeroEquiv.symm

/-- The empty graph. -/
def empty : Diagram (Fin 0) (Fin 0) := Diagram.nil (Fin 0) (Fin 0)

end OpenGraph

end Jacobi
