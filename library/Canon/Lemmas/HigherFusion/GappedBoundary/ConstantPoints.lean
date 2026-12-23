import Canon.Bordism.Higher.Framed
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.Bordism.Higher.ConstFunctor
import Canon.Lemmas.HigherCat.ConstDiscreteObj

/-!
# Two points without arrows between them

The constant triple simplicial space at two points, with constant maps and theories into it: two
1-morphisms are equivalent only if they sit at the same point.

* `HigherFusion.PointModels.twoConst b A`: the constant map to the point `b`.
* `HigherFusion.PointModels.twoTheory b`: the framed theory constant at `b`.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord

noncomputable section

namespace HigherFusion.PointModels

/-- The constant functor at two points. -/
abbrev twoGamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  (Functor.const SegalGamma).obj (NUpleSimplicialSpace.const 3 (discrete.obj Bool))

/-- The constant map to the point `b`. -/
def twoConst (b : Bool) (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) : A ⟶ twoGamma where
  app _ :=
    { app := fun _ => SSet.const (Y := discrete.obj Bool) b
      naturality := fun _ _ _ => by
        ext d z
        rfl }

/-- The framed theory constant at the point `b`. -/
def twoTheory (b : Bool) : (symmMonoidalFun (PBordFrGamma 3 3) twoGamma).Obj :=
  symmMonoidalFun.ofNatTrans (twoConst b _)

/-- Equivalent 1-morphisms sit at the same point. -/
theorem eq_of_isEquivalentObj_arrows_twoGamma {p q : ((twoGamma.obj (1 : ℕ)).curry _⦋1⦌).Obj}
    (h : IsEquivalentObj ((twoGamma.obj (1 : ℕ)).curry _⦋1⦌) p q) : p = q :=
  eq_of_isEquivalentObj_const_discrete (n := 2) (S := Bool) h

/-- The theory constant at `b` has the value `b` at every cell. -/
theorem evalAt_twoTheory (b : Bool) (k : (Fin 3 → SimplexCategory)ᵒᵖ)
    (p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj k) _⦋0⦌) :
    (symmMonoidalFun.evalAt twoGamma k p).app (op ⦋0⦌) (twoTheory b) = b :=
  (symmMonoidalFun.evalAt_ofNatTrans (twoConst b (PBordFrGamma 3 3)) k p).trans rfl

end HigherFusion.PointModels
