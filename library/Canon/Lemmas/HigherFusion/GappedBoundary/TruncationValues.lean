import Canon.Lemmas.HigherFusion.GappedBoundary.EmptyEndsSimplex

/-!
# The values of the truncation of a fully extended theory

The truncation of a fully extended theory takes the values of the theory on the closed 1-manifolds,
on the bordisms between them and on the bordisms between those.

## Main results

* `HigherFusion.π₀_mk_toCell_truncation`: the value of the truncation of a symmetric monoidal
  functor at a loop lies over the value of the functor at the cell of the loop.
* `HigherFusion.π₀_mk_truncation_emptyEnds`: the values of the truncation of a theory at the framed
  bordisms with empty ends.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord

namespace HigherFusion

/-- **The truncation is a restriction.**  Let `Z` be a symmetric monoidal functor from `F` to `A`
and let `x` be any cell of the looping of `F` at the object `e` of `F⟨0⟩`.  It lies over a cell of
`F` of one degree more.  The value of the truncation of `Z` at `x` lies over the value of `Z` at
that cell, up to homotopy in the resolution of `A`. -/
theorem π₀_mk_toCell_truncation {n : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (e : (F.obj (0 : ℕ)).Obj) (Z : (symmMonoidalFun F A).Obj) (k : Fin n → SimplexCategory)
    (x : (((loopGamma 1 F e).obj (1 : ℕ)).obj (op k)) _⦋0⦌) :
    SSet.π₀.mk ((iteratedLooping.toCell 1 ((symmMonoidalFun.resolution A).obj (1 : ℕ)) _ k).app
        (op ⦋0⦌) ((symmMonoidalFun.evalAt (truncationTarget e Z) (op k) x).app (op ⦋0⦌)
          (truncation e Z))) =
      SSet.π₀.mk ((((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)).app
          (op (loopIndex 1 k))).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt A (op (loopIndex 1 k))
          ((iteratedLooping.toCell 1 (F.obj (1 : ℕ)) (gammaBase F e (1 : ℕ)) k).app (op ⦋0⦌)
            x)).app (op ⦋0⦌) Z)) := by
  have h₀ : (symmMonoidalFun.evalAt (truncationTarget e Z) (op k) x).app (op ⦋0⦌)
      (truncation e Z) =
        (((loopGammaMap 1 (symmMonoidalFun.strictify Z) rfl).app (1 : ℕ)).app (op k)).app (op ⦋0⦌)
          x := coherentNat.evalAt_ofNatTrans _ _ _
  rw [h₀]
  have h₁ := congrArg (fun t => t.app (op ⦋0⦌) x)
    (iteratedLoopingMap_app_comp_toCell 1 ((symmMonoidalFun.strictify Z).app (1 : ℕ))
      (objMap_app_gammaBase_of_eq _ rfl (1 : ℕ)) k)
  exact (congrArg SSet.π₀.mk h₁).trans
    (symmMonoidalFun.π₀_mk_strictify Z (1 : ℕ) (op (loopIndex 1 k)) _)

/-- **The truncation of a theory is its restriction to the bordisms of dimensions one to three.**
Let `Z` be a symmetric monoidal functor from the 3-framed bordisms to `A`, and let `p` be a framed
bordism whose ends in the first direction are empty: a closed 1-manifold, a bordism between two such
or a bordism between those, according to the cuts `k` in the other two directions.  The truncation
of `Z` takes at `p`, as a cell of the bordisms of dimensions one to three, the value of `Z` at `p`,
up to homotopy in the resolution of `A`. -/
theorem π₀_mk_truncation_emptyEnds {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3}
    (Z : (symmMonoidalFun framedBordThree.{u} A).Obj) (k : Fin 2 → SimplexCategory)
    (p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op ((consFunctor 2).obj (⦋1⦌, k)))) _⦋0⦌)
    (h : HasEmptySimplexEnds p) :
    SSet.π₀.mk ((iteratedLooping.toCell 1 ((symmMonoidalFun.resolution A).obj (1 : ℕ)) _ k).app
        (op ⦋0⦌) ((symmMonoidalFun.evalAt (truncationTarget emptyBordBase Z) (op k)
          (loopSimplexOfEmptyEnds p h)).app (op ⦋0⦌) (truncation emptyBordBase Z))) =
      SSet.π₀.mk ((((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)).app
          (op (loopIndex 1 k))).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt A (op (loopIndex 1 k)) (ULift.up p)).app (op ⦋0⦌) Z)) :=
  (π₀_mk_toCell_truncation emptyBordBase Z k (loopSimplexOfEmptyEnds p h)).trans
    (congrArg (fun q => SSet.π₀.mk ((((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)).app
      (op (loopIndex 1 k))).app (op ⦋0⦌) ((symmMonoidalFun.evalAt A (op (loopIndex 1 k)) q).app
        (op ⦋0⦌) Z))) (toCell_loopSimplexOfEmptyEnds h))

end HigherFusion
