import Canon.Lemmas.AlgebraicTopology.KanRealization.HomotopyGroups
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct

/-!
# Simplicial spheres are pointed simplices

A sphere at a vertex, in the proofs about the realisation of a Kan complex, is a simplex all of
whose faces are degenerate at the vertex. These are Mathlib's pointed simplices `SSet.PtSimplex`,
the maps from the standard simplex that are constant on its boundary.

## Main definitions and results

* `Published3.Links.PointedSimplex.equiv`: the bijection.
* `Published3.Links.PointedSimplex.isSphere_iff`
-/

open CategoryTheory Simplicial

universe u

namespace Published3.Links.PointedSimplex

open SSet

variable {X : SSet.{u}} {v : X _⦋0⦌} {n : ℕ}

/-- The simplex degenerate at a vertex is the constant map. -/
private theorem yonedaEquiv_symm_constSimplex :
    yonedaEquiv.symm (constSimplex v n) = (const v : Δ[n] ⟶ X) := by
  rw [Equiv.symm_apply_eq]
  rfl

/-- The spheres at a vertex are Mathlib's pointed simplices. -/
def equiv : {s : X _⦋n + 1⦌ // IsSphere v s} ≃ X.PtSimplex (n + 1) v where
  toFun s :=
    { map := yonedaEquiv.symm s.1
      comm := boundary.hom_ext fun i => by
        have h : stdSimplex.δ i ≫ yonedaEquiv.symm s.1 = const v := by
          rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.2 i, yonedaEquiv_symm_constSimplex]
        exact h }
  invFun f := ⟨yonedaEquiv f.map, fun i => by
    rw [← stdSimplex.yonedaEquiv_δ_comp, PtSimplex.δ_map]
    rfl⟩
  left_inv s := Subtype.ext (yonedaEquiv.apply_symm_apply s.1)
  right_inv f := RelativeMorphism.ext (yonedaEquiv.symm_apply_apply f.map)

/-- A simplex is a sphere at a vertex exactly when it is the simplex of a pointed simplex. -/
theorem isSphere_iff (s : X _⦋n + 1⦌) :
    IsSphere v s ↔ ∃ f : X.PtSimplex (n + 1) v, yonedaEquiv f.map = s := by
  refine ⟨fun h => ⟨equiv ⟨s, h⟩, yonedaEquiv.apply_symm_apply s⟩, ?_⟩
  rintro ⟨f, rfl⟩
  exact (equiv.symm f).2

end Published3.Links.PointedSimplex
