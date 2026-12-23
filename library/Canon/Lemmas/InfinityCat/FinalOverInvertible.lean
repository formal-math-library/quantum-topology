import Canon.Lemmas.InfinityCat.InitialOverInvertible
import Canon.Lemmas.InfinityCat.RelativeAdjoint.RightPreservesCartesian
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite

/-!
# Final vertices over a map and invertible edges

Being final over an inner fibration of quasicategories passes along invertible edges, as being
initial over its opposite does.

## Main results

* `InfinityCat.IsFinalOver.of_isInitialOver_op`: vertices whose opposite is initial.
* `InfinityCat.IsFinalOver.of_invertible_edge`: the transfer.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {Z Y : SSet.{u}} {π : Z ⟶ Y} {z z' : Z _⦋0⦌}

/-- A vertex that is initial over the opposite of a map is final over the map. -/
theorem IsFinalOver.of_isInitialOver_op
    (hz : IsInitialOver (opFunctor.map π) (opObjEquiv.symm z)) : IsFinalOver π z := by
  intro n σ τ hστ hσ
  obtain ⟨L, hL, hLπ⟩ := hz n (boundaryReverse σ) (simplexReverse τ)
    (by rw [boundary_ι_comp_simplexReverse, ← hστ]; rfl)
    (by rw [boundaryReverse_app_vertex, Fin.rev_zero, hσ])
  refine ⟨simplexReverse L ≫ opFunctorCompOpFunctorIso.hom.app Z, ?_, ?_⟩
  · rw [← Category.assoc, boundary_ι_comp_simplexReverse, hL, boundaryReverse_boundaryReverse]
  · have e : (simplexReverse L ≫ opFunctorCompOpFunctorIso.hom.app Z) ≫ π =
        simplexReverse (L ≫ opFunctor.map π) ≫ opFunctorCompOpFunctorIso.hom.app Y := rfl
    rw [e, hLπ]
    ext m x
    refine congrArg (τ.app m) ?_
    exact (congrArg stdSimplex.objEquiv.symm (SimplexCategory.rev_map_rev_map _)).trans
      (stdSimplex.objEquiv.symm_apply_apply _)

/-- **Being final over a map passes along an invertible edge.** -/
theorem IsFinalOver.of_invertible_edge [InnerFibration π] [Quasicategory Z] [Quasicategory Y]
    (e : Edge z z') (he : IsInvertibleEdge e) (hz : IsFinalOver π z') : IsFinalOver π z := by
  have : Quasicategory Z.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory Y.op := SSet.JoyalHorn.quasicategory_op
  have : InnerFibration (opFunctor.map π) := SSet.JoyalHorn.innerFibration_op
  exact .of_isInitialOver_op
    (hz.isInitialOver_op.of_invertible_edge (opEdge e) ((isInvertibleEdge_opEdge_iff e).2 he))

end InfinityCat
