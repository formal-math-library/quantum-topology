import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.KanFibrewise

/-!
# Edges over degenerate edges

If every loop at the image of a vertex in the base of a Kan fibration bounds, an edge of the total
space between two vertices with the same image can be replaced by one over the degenerate edge.

## Main results

* `InfinityCat.exists_edge_over_degenerate`
-/

universe u

open CategoryTheory SSet Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen

namespace InfinityCat

/-- **Vertices over the same vertex which are joined are joined over the degenerate edge**, if
triangles in the base bound. -/
theorem exists_edge_over_degenerate {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    (hB : ∀ a : (∂Δ[2] : SSet.{u}) ⟶ B, ∃ b, ∂Δ[2].ι ≫ b = a) {x y : E _⦋0⦌} (l : Edge x y)
    (hxy : p.app _ x = p.app _ y) :
    ∃ l' : Edge x y, p.app _ l'.edge = B.σ 0 (p.app _ x) := by
  let e₀₁ : Edge (p.app _ x) (p.app _ x) := Edge.mk (p.app _ l.edge)
    ((NatTrans.naturality_apply p (SimplexCategory.δ (1 : Fin 2)).op l.edge).symm.trans
      (congrArg _ l.src_eq))
    (((NatTrans.naturality_apply p (SimplexCategory.δ (0 : Fin 2)).op l.edge).symm.trans
      (congrArg _ l.tgt_eq)).trans hxy.symm)
  obtain ⟨σ, -, hσ⟩ := exists_boundary_two e₀₁ (.id (p.app _ x)) (.id (p.app _ x))
  obtain ⟨c⟩ := hσ.1 (hB σ)
  obtain ⟨R, hR, hpR⟩ := exists_two_simplex_of_fibration p 1 ![E.σ 0 y, l.edge, l.edge]
    (fun j k hj hk hjk => by
      fin_cases j <;> fin_cases k <;>
        first | exact absurd hjk (by decide) | exact absurd rfl hj | exact absurd rfl hk |
          exact (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) y).trans l.tgt_eq.symm)
    c.simplex (fun j hj => by
      fin_cases j
      · refine c.d₀.trans ?_
        rw [Edge.id_edge, hxy]
        exact (NatTrans.naturality_apply p (SimplexCategory.σ (0 : Fin 1)).op y).symm
      · exact absurd rfl hj
      · exact c.d₂)
  have h₀ : E.δ 0 R = E.σ 0 y := hR 0 (by decide)
  have h₂ : E.δ 2 R = l.edge := hR 2 (by decide)
  refine ⟨Edge.mk (E.δ 1 R)
    ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl _).symm.trans
      ((congrArg (E.δ 1) h₂).trans l.src_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl _).trans
      ((congrArg (E.δ 0) h₀).trans (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) y))), ?_⟩
  refine (NatTrans.naturality_apply p (SimplexCategory.δ (1 : Fin 3)).op R).trans ?_
  exact (congrArg (B.δ 1) hpR).trans (c.d₁.trans (Edge.id_edge _))

end InfinityCat
