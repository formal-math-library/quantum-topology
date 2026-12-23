import Canon.InfinityCat.SymmetricMonoidal

/-!
# Edges of the nerve of pointed finite sets over the maps `ρ^j` and the fold map

A family of edges of `N(Fin_*)` with a common source is determined by its underlying
`1`-simplices: if these are the edges `ρ^j` and the fold edge, the common source is
`{*, 1, …, n}` and all targets are `{*, 1}`.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- In the nerve of pointed finite sets, a family of `n` edges with a common source whose
underlying edges are the edges `ρ^j`, together with an edge with the same source whose
underlying edge is the fold edge, is the family of the edges `ρ^j` together with the fold
edge: the common source is `{*, 1, …, n}` and all targets are `{*, 1}`. -/
theorem NFin.exists_heq_rho_fold {n : ℕ} {Xs Y : NFin.{u} _⦋0⦌} {X : Fin n → NFin.{u} _⦋0⦌}
    (e : ∀ j, Edge Xs (X j)) (f : Edge Xs Y) (he : ∀ j, (e j).edge = (NFin.rho n j).edge)
    (hf : f.edge = (NFin.fold n).edge) :
    ∃ (_ : Xs = NFin.pt n) (_ : Y = NFin.pt 1) (_ : X = fun _ => NFin.pt 1),
      HEq e (NFin.rho.{u} n) ∧ HEq f (NFin.fold.{u} n) := by
  have hXs : Xs = NFin.pt n :=
    f.src_eq.symm.trans ((congrArg (NFin.δ 1) hf).trans (NFin.fold n).src_eq)
  have hY : Y = NFin.pt 1 :=
    f.tgt_eq.symm.trans ((congrArg (NFin.δ 0) hf).trans (NFin.fold n).tgt_eq)
  have hX : X = fun _ => NFin.pt 1 := funext fun j =>
    (e j).tgt_eq.symm.trans ((congrArg (NFin.δ 0) (he j)).trans (NFin.rho n j).tgt_eq)
  subst hXs hY hX
  exact ⟨rfl, rfl, rfl, heq_of_eq (funext fun j => Edge.ext (he j)), heq_of_eq (Edge.ext hf)⟩

end InfinityCat
