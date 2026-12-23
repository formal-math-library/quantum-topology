import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Edges lift along fibrations

## Main results

* `FusionFieldTheory.exists_edge_lift`: edges lift from their start.
-/

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

namespace FusionFieldTheory

variable {E B : SSet.{u}}

/-- An edge of the base of a fibration lifts from a point over its start. -/
theorem exists_edge_lift (p : E ⟶ B) [Fibration p] (g : B _⦋1⦌) (x : E _⦋0⦌)
    (hx : p.app _ x = B.δ 1 g) : ∃ a : E _⦋1⦌, E.δ 1 a = x ∧ p.app _ a = g := by
  obtain ⟨φ, hφ, hφp⟩ := SSet.horn.IsCompatible.exists_lift (n := 0) (i := (0 : Fin 2))
    (f := fun _ _ => SSet.yonedaEquiv.symm x) (by simp) p (SSet.yonedaEquiv.symm g)
    fun j hj => by
      obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj
      rw [SSet.yonedaEquiv_symm_comp, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hx]
  refine ⟨SSet.yonedaEquiv φ, ?_, ?_⟩
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hφ 1 (by decide), Equiv.apply_symm_apply]
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hφp).trans (Equiv.apply_symm_apply _ _))

/-- The degenerate edge at a point is the constant map. -/
theorem yonedaEquiv_symm_σ (x : B _⦋0⦌) :
    (SSet.yonedaEquiv.symm (B.σ 0 x) : Δ[1] ⟶ B) = SSet.const x :=
  SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
    (congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ => B.map k.op x) (Subsingleton.elim _ _)))

end FusionFieldTheory
