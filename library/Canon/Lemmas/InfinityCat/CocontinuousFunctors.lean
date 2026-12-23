import Canon.InfinityCat.CocontinuousFunctors
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Objects of the infinity-category of colimit-preserving functors
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- A vertex of the maps out of `C` is an object of `Fun^L(C, E)` exactly when the functor that
it stands for preserves small colimits. -/
theorem mem_cocontinuousFunctors_iff {C E : SSet.{u}} (x : ((ihom C).obj E) _⦋0⦌) :
    x ∈ (cocontinuousFunctors.{w} C E).obj _ ↔
      SSet.PreservesSmallColimits.{w} ((homVertexEquiv C E).symm x) := by
  refine (vertex_mem_fullSubcomplex_iff x).trans ?_
  suffices h : lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C) ≫
      MonoidalClosed.uncurry (yonedaEquiv.symm x) = (homVertexEquiv C E).symm x by
    rw [← h]; rfl
  rw [homVertexEquiv_symm_eq_lift_ev]
  rw [MonoidalClosed.uncurry_eq, ← Category.assoc]
  congr 1

end InfinityCat
