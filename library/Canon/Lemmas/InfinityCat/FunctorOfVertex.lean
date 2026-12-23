import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# The functor of a vertex of a simplicial set of maps

## Main results

* `InfinityCat.lift_comp_uncurry_homVertexEquiv`: the vertex of a functor gives it back.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- The functor that the vertex of `G` stands for is `G`. -/
theorem lift_comp_uncurry_homVertexEquiv {C E : SSet.{u}} (G : C ⟶ E) :
    lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C) ≫
      MonoidalClosed.uncurry (yonedaEquiv.symm (homVertexEquiv C E G)) = G := by
  refine Eq.trans ?_ (Equiv.symm_apply_apply (homVertexEquiv C E) G)
  rw [homVertexEquiv_symm_eq_lift_ev, MonoidalClosed.uncurry_eq, ← Category.assoc]
  congr 1

end InfinityCat
