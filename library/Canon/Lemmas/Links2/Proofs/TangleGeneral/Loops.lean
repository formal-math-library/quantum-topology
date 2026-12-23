import Canon.HigherCat.LoopingAt
import Canon.TangleGeneral.Values.Proofs.Pointed.Plane

/-!
# Loops with strict ends are the looping

In the proofs on the general tangle hypothesis the loops at an object of an (n+1)-uple simplicial
space are the arrows both of whose ends are the object, `TangleGeneral.Values.loopFibre`.  In the
official looping `HigherCat.NUpleSimplicialSpace.looping` the ends are joined to the object by
paths.  Constant paths give a map from the first to the second.  It is an equivalence at every level
when the pair of ends is a Kan fibration at every level, which holds for every injectively fibrant
diagram.

## Main results

* `Published2.Links.BasedLoops.exists_toLooping`: the comparison with the looping.
* `Published2.Links.BasedLoops.fibration_endsMap`: it is an equivalence for injectively fibrant
  diagrams.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat TangleGeneral.Values
open HomotopicalAlgebra SSet.modelCategoryQuillen

namespace Published2.Links.BasedLoops

variable {n : ℕ}

/-- The degenerate loop at an object, with constant paths, is the identity arrow. -/
theorem toHoFibre_loopPoint (X : NUpleSimplicialSpace.{0} (n + 1)) (x : X.Obj) :
    NUpleSimplicialSpace.objMap (toHoFibre X x) (loopPoint X x) = X.idHom x := by
  let c : Δ[0] ⟶ (loopFibre X x).obj (op (zeroIndex n)) := SSet.const (loopPoint X x)
  refine (congrArg _ (SSet.yonedaEquiv_const (loopPoint X x)).symm).trans
    ((SSet.yonedaEquiv_comp c ((toHoFibre X x).app (op (zeroIndex n)))).symm.trans
      (congrArg SSet.yonedaEquiv ?_))
  have w := NatTrans.congr_app (isPullback_loopFibre X x).w (op (zeroIndex n))
  have w' : (c ≫ (loopSub X x).ι.app (op (zeroIndex n))) ≫ (endsMap X).app (op (zeroIndex n)) =
      (c ≫ SSet.stdSimplex.isTerminalObj₀.from _) ≫ (endsPoint X x).app (op (zeroIndex n)) := by
    rw [Category.assoc, Category.assoc]
    exact congrArg _ w
  refine (hoPullback.comp_lift w c).trans (hoPullback.lift_congr w' ?_ ?_)
  · refine (SSet.const_comp _ _).trans ((congrArg SSet.const ?_).trans (SSet.const_comp _ _).symm)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) _) x)
    exact congrArg (fun t => (X.map t).app (op ⦋0⦌) x)
      (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The loops with strict ends map to the looping.  The map keeps the arrow of a loop and carries
the degenerate loop to the identity arrow, and it is an equivalence at every level when the pair of
ends is a Kan fibration at every level. -/
theorem exists_toLooping (X : NUpleSimplicialSpace.{0} (n + 1)) (x : X.Obj) :
    ∃ φ : loopFibre X x ⟶ X.looping x,
      (∀ K, φ.app K ≫ hoPullback.fst _ _ = (loopSub X x).ι.app K) ∧
        NUpleSimplicialSpace.objMap φ (loopPoint X x) = X.idHom x ∧
          ((∀ K, Fibration ((endsMap X).app K)) → ∀ K, HigherCat.IsWeakEquivalence (φ.app K)) := by
  refine ⟨toHoFibre X x, fun K => hoPullback.lift_fst
    (NatTrans.congr_app (isPullback_loopFibre X x).w K), toHoFibre_loopPoint X x, fun h K => ?_⟩
  have : Fibration (((evaluation _ SSet.{0}).obj K).map (endsMap X)) := h K
  exact isWeakEquivalence_hoPullback_lift_of_fibration_fst
    ((isPullback_loopFibre X x).map ((evaluation _ SSet.{0}).obj K))

/-- The pair of ends of an injectively fibrant diagram is a Kan fibration at every level. -/
theorem fibration_endsMap {X : NUpleSimplicialSpace.{0} (n + 1)}
    (hX : Canon.IsInjectivelyFibrant X) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Fibration ((endsMap X).app K) :=
  (isInjectiveFibration_endsMap hX).fibration_app K

end Published2.Links.BasedLoops
