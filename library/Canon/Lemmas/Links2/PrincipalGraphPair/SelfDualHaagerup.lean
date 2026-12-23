import Canon.PrincipalGraph.Haagerup
import Canon.Published2.PrincipalGraphPair.Basic

/-!
# The Haagerup graphs with all even vertices self-dual

This pair of principal graphs differs from the Haagerup pair only in the duality of the two ends of
the first graph. There are different numbers of paths around its 4-partite graph between two
vertices of depth five.
-/

namespace Published2.PrincipalGraphPair

open Published2.PointedGraph

/-- For finite graphs the numbers of paths either way around the 4-partite graph are finite sums. -/
theorem nonempty_paths_equiv_iff {V W : Type} [Fintype V] [Fintype W] (P : PrincipalGraphPair V W)
    (x y : V ⊕ W) : Nonempty ((Σ z, Fin (P.adj x z) × Fin (P.adj (P.dual z) (P.dual y))) ≃
      Σ z, Fin (P.adj (P.dual x) (P.dual z)) × Fin (P.adj z y)) ↔
    ∑ z, P.adj x z * P.adj (P.dual z) (P.dual y) = ∑ z, P.adj (P.dual x) (P.dual z) * P.adj z y := by
  rw [← Fintype.card_eq]
  simp [Fintype.card_sigma]

/-- The depths of the vertices of the two Haagerup graphs. -/
def haagerupDepth : Fin 10 ⊕ Fin 8 → ℕ :=
  Sum.elim ![0, 1, 2, 3, 4, 5, 6, 4, 5, 6] ![0, 1, 2, 3, 4, 4, 5, 5]

private theorem isLevel_haagerup : IsLevel PointedGraph.haagerup fun v => haagerupDepth (.inl v) :=
  ⟨rfl, by decide, by decide⟩

private theorem isLevel_haagerupDual :
    IsLevel PointedGraph.haagerupDual fun w => haagerupDepth (.inr w) :=
  ⟨rfl, by decide, by decide⟩

theorem depth_haagerup (x : Fin 10 ⊕ Fin 8) :
    Sum.elim (depth PointedGraph.haagerup) (depth PointedGraph.haagerupDual) x = haagerupDepth x :=
  x.rec isLevel_haagerup.depth_eq isLevel_haagerupDual.depth_eq

/-- The Haagerup graphs with all even vertices self-dual. -/
def selfDualHaagerup : PrincipalGraphPair (Fin 10) (Fin 8) where
  principal := .haagerup
  dualPrincipal := .haagerupDual
  isConnected_principal := isLevel_haagerup.isConnected
  isConnected_dualPrincipal := isLevel_haagerupDual.isConnected
  depth_ne_principal _ _ := isLevel_haagerup.depth_ne
  depth_ne_dualPrincipal _ _ := isLevel_haagerupDual.depth_ne
  dual := Sum.elim
    ![.inl 0, .inr 1, .inl 2, .inr 3, .inl 4, .inr 6, .inl 6, .inl 7, .inr 7, .inl 9]
    ![.inr 0, .inl 1, .inr 2, .inl 3, .inr 4, .inr 5, .inl 5, .inl 8]
  dual_dual := by decide
  depth_dual := by
    simp only [depth_haagerup, Nat.cast_inj]
    decide
  isLeft_dual_inl v := by
    rw [isLevel_haagerup.mem_evenVertices]
    revert v
    decide
  isRight_dual_inr w := by
    rw [isLevel_haagerupDual.mem_evenVertices]
    revert w
    decide

end Published2.PrincipalGraphPair
