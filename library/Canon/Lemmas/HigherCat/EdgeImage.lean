import Canon.HigherCat.HoCat
import Canon.Lemmas.HigherCat.HoCat

/-!
# Images of edges in the homotopy category

## Main results

* `HigherCat.hoCat.exists_map_homOfEdge_eq`: the functor of a map sends the class of an edge to
  that of its image.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The functor of a map sends the class of an edge to the class of its image. -/
theorem hoCat.exists_map_homOfEdge_eq {X Y : NUpleSimplicialSpace.{u} (0 + 1)}
    (f : X ⟶ Y) {x x' : X.Obj} (a : (X.zeroSlice _⦋1⦌) _⦋0⦌) (hs : edgeSource _ a = X.objZero x)
    (ht : edgeTarget _ a = X.objZero x') :
    ∃ hs' ht', (hoCat.map f).map (hoCat.homOfEdge a hs ht) =
      hoCat.homOfEdge (x := NUpleSimplicialSpace.objMap f x)
        (y := NUpleSimplicialSpace.objMap f x')
        ((f.app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌) a) hs' ht' := by
  let φ : X.zeroSlice ⟶ Y.zeroSlice :=
    Functor.whiskerRight (NUpleSimplicialSpace.curryMap f)
      ((evaluation _ _).obj (op (zeroIndex 0)))
  have e : ∀ z : X.Obj, (φ.app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero z) =
      Y.objZero (NUpleSimplicialSpace.objMap f z) := fun z ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (f.naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op) (op ⦋0⦌)) z
  refine ⟨?_, ?_, (hoCat.map_map_homMk f _).trans
    (congrArg (fun t ↦ hoCat.homMk (x := NUpleSimplicialSpace.objMap f x)
      (y := NUpleSimplicialSpace.objMap f x') t) ?_)⟩
  · exact (edgeSource_map φ a).trans ((congrArg _ hs).trans (e x))
  · exact (edgeTarget_map φ a).trans ((congrArg _ ht).trans (e x'))
  dsimp only [NUpleSimplicialSpace.objMap, NUpleSimplicialSpace.homSpaceMap, hoPullbackFunctor.map]
  exact congrArg SSet.yonedaEquiv ((hoPullback.lift_map _ _ _ _ _ _).trans
    (hoPullback.lift_congr _ (SSet.const_comp _ _) (Category.comp_id _)))

end HigherCat
