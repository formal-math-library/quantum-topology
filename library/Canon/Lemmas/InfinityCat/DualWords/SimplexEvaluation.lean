import Canon.Lemmas.InfinityCat.LinearAdjoint.MateComparison
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RigidDiagrams

/-!
# Simplices read in a monoidal infinity-category

Let `p : A ⟶ N(Δᵒᵖ)` be a monoidal infinity-category and let the simplices of a rigid simplicial
infinity-category `X` be read in `A`.  The objects that come from `X` then act on each left-tensored
infinity-category; `SimplexAdjunction` shows that their duals act by adjoint functors.

## Main definitions

* `Supplements.SimplexEvaluation X p`: a reading of the simplices of `X` in `A`.
* `Supplements.SimplexEvaluation.point`: the object given by a simplex of dimension one.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open CategoryTheory.SegalAction InfinityCat InfinityCat.HomotopyAction

noncomputable section

namespace Supplements

/-- The simplices, as objects of the base of a monoidal infinity-category. -/
def simplexPoints : SimplexCategoryᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ :=
  Functor.op
    { obj := fun k => DeltaN.of fun _ => k
      map := fun f => (fun _ => f : DeltaN.of.{u} (fun _ : Fin 1 => _) ⟶ DeltaN.of fun _ => _) }

/-- A reading in `A` of the simplices of `X`: each `k`-simplex gives an object over `[k]`, with its
coCartesian pushforwards, compatibly with the maps of simplices. -/
structure SimplexEvaluation (X : SimplicialObject SSet.{u}) {A : SSet.{u}}
    (p : A ⟶ NDelta.{u} 1) where
  map (k : SimplexCategoryᵒᵖ) : X.obj k ⊗ nerve (Under (simplexPoints.{u}.obj k)) ⟶ A
  map_proj (k : SimplexCategoryᵒᵖ) : map k ≫ p = snd _ _ ≫ nerveMap (Under.forget _)
  map_naturality {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) :
    X.map θ ▷ _ ≫ map l = X.obj k ◁ nerveMap (Under.map (simplexPoints.map θ)) ≫ map k
  isCoCartesianEdge (k : SimplexCategoryᵒᵖ) (x : (X.obj k) _⦋0⦌)
    (e : (nerve (Under (simplexPoints.{u}.obj k))) _⦋1⦌) :
    IsCoCartesianEdge p ((map k).app _ ((X.obj k).σ 0 x, e))

namespace SimplexEvaluation

variable {X : SimplicialObject SSet.{u}} {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
  (E : SimplexEvaluation X p)

/-- The object of `A` that a simplex of `X` of dimension one gives. -/
def point (x : X _⦋1⦌ _⦋0⦌) : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌ :=
  ⟨(E.map (op ⦋1⦌)).app _ (x, nerveEquiv.symm (Under.mk (𝟙 _))), (vertex_mem_fibre_iff _ _ _).2 (by
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (E.map_proj (op ⦋1⦌)) (op ⦋0⦌)) _).trans ?_
    rfl)⟩

end SimplexEvaluation

end Supplements

end
