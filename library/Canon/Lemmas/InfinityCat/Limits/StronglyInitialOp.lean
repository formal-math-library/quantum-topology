/-
Strongly initial vertices are the strongly final vertices of the opposite.
-/
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp

/-!
# Strongly initial vertices in the opposite

## Main results

* `InfinityCat.isStronglyInitial_iff_isStronglyFinal_op`: a vertex is strongly initial exactly when
  it is strongly final in the opposite.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- **A vertex is strongly initial exactly when it is strongly final in the opposite.** -/
theorem isStronglyInitial_iff_isStronglyFinal_op {X : SSet.{u}} (x : X _⦋0⦌) :
    IsStronglyInitial x ↔ IsStronglyFinal (opObjEquiv.symm x : X.op _⦋0⦌) := by
  constructor
  · intro h n σ hσ
    obtain ⟨τ, hτ⟩ := h n (boundaryReverse σ ≫ opFunctorCompOpFunctorIso.hom.app X) (by
      change opObjEquiv (opObjEquiv ((boundaryReverse σ).app _ (boundaryVertex n 0))) = x
      rw [boundaryReverse_app_vertex, Fin.rev_zero, hσ]
      rfl)
    refine ⟨simplexReverse τ, ?_⟩
    rw [boundary_ι_comp_simplexReverse, hτ]
    ext m z
    refine congrArg (σ.app m) (Subtype.ext ?_)
    exact (congrArg stdSimplex.objEquiv.symm (SimplexCategory.rev_map_rev_map _)).trans
      (stdSimplex.objEquiv.symm_apply_apply _)
  · intro h n σ hσ
    obtain ⟨τ, hτ⟩ := h n (boundaryReverse σ) (by
      rw [boundaryReverse_app_vertex, Fin.rev_last, hσ])
    refine ⟨simplexReverse τ ≫ opFunctorCompOpFunctorIso.hom.app X, ?_⟩
    rw [← Category.assoc, boundary_ι_comp_simplexReverse, hτ, boundaryReverse_boundaryReverse]

end InfinityCat
