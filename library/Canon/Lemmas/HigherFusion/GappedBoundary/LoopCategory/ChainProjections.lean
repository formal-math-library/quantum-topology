/-
Projections from chains of endomorphisms to simplices.
-/
import Canon.HigherFusion.GappedBoundary.LoopCategory
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.BicharacterLoops

/-!
# Projections from chains of endomorphisms

A chain of endomorphisms of an object has an underlying simplex of the first direction, compatibly
with structure maps, induced maps and edges.

* `HigherFusion.chainsFst`: the projection.
-/

universe u v w

open CategoryTheory Limits MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

variable {n : ℕ}


/-- The projection from the chains of endomorphisms to the simplices of the first direction. -/
def chainsFst {Y : NUpleSimplicialSpace.{u} (n + 1)} (y : Y.Obj) (a : SimplexCategory) :
    endChainSpace Y y a ⟶ Y.curry.obj (op a) :=
  hoPullbackFunctor.fst (chainVertices Y a) (Pi.lift fun _ => Y.objPoint y)

/-- The projection commutes with the structure maps. -/
theorem endChainsMap_comp_chainsFst {Y : NUpleSimplicialSpace.{u} (n + 1)} (y : Y.Obj)
    {a b : SimplexCategory} (φ : b ⟶ a) :
    endChainsMap y φ ≫ chainsFst y b = chainsFst y a ≫ Y.curry.map φ.op :=
  hoPullbackFunctor_map_fst _ _ _ _ _

/-- The projection commutes with induced maps. -/
theorem endChainsPush_comp_chainsFst {Y Y' : NUpleSimplicialSpace.{u} (n + 1)} (g : Y ⟶ Y')
    {y : Y.Obj} {y' : Y'.Obj} (h : objMap g y = y') (a : SimplexCategory) :
    endChainsPush g h a ≫ chainsFst y' a = chainsFst y a ≫ (curryMap g).app (op a) :=
  hoPullbackFunctor_map_fst _ _ _ _ _

/-- An edge of a chain, read in the simplices of the first direction. -/
theorem chainEdge_comp_fst {Y : NUpleSimplicialSpace.{u} (n + 1)} (y : Y.Obj)
    {a : SimplexCategory} (f : ⦋1⦌ ⟶ a) :
    chainEdge y f ≫ homSpaceFst Y y y =
      chainsFst y a ≫ Y.curry.map f.op := by
  refine Eq.trans ?_ (endChainsMap_comp_chainsFst y f)
  refine (Category.assoc _ _ _).trans (congrArg (endChainsMap y f ≫ ·) ?_)
  exact (hoPullbackFunctor_map_fst _ _ _ _ _).trans (Category.comp_id _)

end HigherFusion

end
