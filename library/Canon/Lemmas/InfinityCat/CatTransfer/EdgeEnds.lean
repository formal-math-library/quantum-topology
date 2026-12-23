import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# The ends of the cylinder of an edge of maps

An edge of the simplicial set of maps is a map out of a cylinder, and its vertices are the two ends.

## Main results

* `InfinityCat.CatTransfer.homVertexEquiv_symm_ends`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (uncurry)
open SSet (yonedaEquiv)

namespace InfinityCat.CatTransfer

variable {X W : SSet.{u}}

/-- An end of the cylinder of a map from the interval to the simplicial set of maps. -/
theorem lift_const_comp_uncurry (φ : (Δ[1] : SSet.{u}) ⟶ (ihom X).obj W) (i : Fin 2) :
    lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry φ =
      (homVertexEquiv X W).symm (φ.app _ (stdSimplex.obj₀Equiv.symm i)) := by
  rw [homVertexEquiv_symm_eq_lift_ev, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc,
    const_comp]

/-- The ends of the cylinder of an edge of the simplicial set of maps. -/
theorem homVertexEquiv_symm_ends {v w : ((ihom X).obj W) _⦋0⦌} (e : Edge v w) :
    ι₀ ≫ uncurry (yonedaEquiv.symm e.edge) = (homVertexEquiv X W).symm v ∧
      ι₁ ≫ uncurry (yonedaEquiv.symm e.edge) = (homVertexEquiv X W).symm w := by
  have h (i : Fin 2) (j : Fin 2) (hij : stdSimplex.obj₀Equiv.symm j =
      stdSimplex.objEquiv.symm (SimplexCategory.δ i)) :
      (yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
        ((ihom X).obj W).δ i e.edge := by
    rw [hij]
    exact SSet.yonedaEquiv_symm_app_objEquiv_symm _ _
  refine ⟨(lift_const_comp_uncurry _ 0).trans (congrArg _ ((h 1 0 ?_).trans e.src_eq)),
    (lift_const_comp_uncurry _ 1).trans (congrArg _ ((h 0 1 ?_).trans e.tgt_eq))⟩ <;>
  · ext t
    fin_cases t
    rfl

end InfinityCat.CatTransfer
