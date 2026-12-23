import Canon.HigherFusion.GappedBoundary.LoopCategory
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Chains of two endomorphisms as composition witnesses

## Main definitions and results

* `FurtherTheory.chainTwoToComp`: a chain of two endomorphisms as a composition witness.
* `FurtherTheory.chainTwoToComp_sides`: its sides.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion

noncomputable section

namespace FurtherTheory

variable {n : ℕ} (Y : NUpleSimplicialSpace.{u} (n + 2)) (y : Y.Obj)

/-- A chain of two endomorphisms as a composition witness. -/
def chainTwoToComp : endChainSpace Y y ⦋2⦌ ⟶ Y.compSpace y y y :=
  hoPullbackFunctor.map (𝟙 _) (𝟙 _)
    (CartesianMonoidalCategory.lift (Limits.Pi.π _ 0)
      (CartesianMonoidalCategory.lift (Limits.Pi.π _ 1) (Limits.Pi.π _ 2)))
    (by ext : 1 <;> [skip; ext : 1] <;> simp [chainVertices])
    (by ext : 1 <;> [skip; ext : 1] <;> simp)

/-- The sides of the witness of a chain are its edges. -/
theorem chainTwoToComp_sides :
    chainTwoToComp Y y ≫ Y.compFirst y y y = chainEdge y (SimplexCategory.δ (2 : Fin 3)) ∧
      chainTwoToComp Y y ≫ Y.compSecond y y y = chainEdge y (SimplexCategory.δ (0 : Fin 3)) ∧
      chainTwoToComp Y y ≫ Y.compComposite y y y =
        chainEdge y (SimplexCategory.δ (1 : Fin 3)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · dsimp only [chainTwoToComp, chainEdge, endChainsMap, endChainsOneToHom, compFirst, compSecond,
      compComposite]
    refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
      (Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm)
    refine hoPullbackFunctor.map_congr _ _ ?_ rfl ?_
    · simp [SimplicialObject.δ]
    · ext : 1 <;> simp <;> rfl

end FurtherTheory

end
