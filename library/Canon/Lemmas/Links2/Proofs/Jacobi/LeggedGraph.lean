/-
The uni-trivalent graphs of the proofs and the official ones.
-/
import Canon.Jacobi.Diagram
import Canon.Other.Proofs.FiniteType.LeggedGraph
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Uni-trivalent graphs

An official uni-trivalent graph `Jacobi.Diagram V L` and a graph `Canon.FiniteType.LeggedGraph V L`
of the proofs are the same data, a pairing of the half-edges at the trivalent vertices `V` and the
legs `L`; only the official graphs are finite by definition.  So the two notions agree for finite
`V` and `L`, and only for these.

## Main statements

* `Published2.Links.LeggedGraph.equiv`: the bijection for finite sets of vertices and legs.
* `Published2.Links.LeggedGraph.exists_bijective_iff`: there is a bijection that keeps the pairing
  exactly if both sets are finite.
-/

namespace Published2.Links.LeggedGraph

open Canon.FiniteType

variable {V L : Type}

/-- The graphs of the proofs with finitely many vertices and legs are the official graphs. -/
@[simps]
def equiv [Finite V] [Finite L] : LeggedGraph V L ≃ Jacobi.Diagram V L where
  toFun G := { pair := G.mate, pair_pair := G.mate_mate, pair_ne := G.mate_ne }
  invFun D := { mate := D.pair, mate_mate := D.pair_pair, mate_ne := D.pair_ne }
  left_inv _ := rfl
  right_inv _ := rfl

/-- An infinite set of half-edges has a pairing. -/
theorem nonempty_of_infinite [Infinite (LeggedPort V L)] : Nonempty (LeggedGraph V L) := by
  obtain ⟨e⟩ := Cardinal.eq.1 (Cardinal.add_mk_eq_self (α := LeggedPort V L))
  exact ⟨{
    mate := (e.symm.trans (Equiv.sumComm _ _)).trans e
    mate_mate p := by simp
    mate_ne p h := by
      obtain ⟨x | x, rfl⟩ := e.surjective p <;> simp at h }⟩

/-- The official graphs on the vertices `V` and the legs `L` correspond to the graphs of the proofs
on the same half-edges with the same pairing exactly if `V` and `L` are finite. -/
theorem exists_bijective_iff :
    (∃ f : Jacobi.Diagram V L → LeggedGraph V L, (∀ D, (f D).mate = D.pair) ∧
      Function.Bijective f) ↔ Finite V ∧ Finite L := by
  constructor
  · rintro ⟨f, -, hf⟩
    by_contra h
    have : Infinite (LeggedPort V L) := by
      rw [← not_finite_iff_infinite]
      refine fun _ => h ⟨?_, Finite.sum_right (V × Fin 3)⟩
      exact Finite.of_injective (fun v : V => (.inl (v, 0) : LeggedPort V L)) fun v w h => by
        simpa using h
    obtain ⟨D, -⟩ := hf.2 nonempty_of_infinite.some
    exact h ⟨D.finite_vertices, D.finite_legs⟩
  · rintro ⟨_, _⟩
    exact ⟨equiv.symm, fun _ => rfl, equiv.symm.bijective⟩

end Published2.Links.LeggedGraph
