import Canon.HigherCat.InvertibleTheories
import Canon.Lemmas.HigherCat.PathSpace
import Canon.Lemmas.HigherCat.TerminalLevels

/-!
# Maps constant at a unit

Every point of the value at `⟨0⟩` gives a map from any functor on Segal's category that sends all
cells to degenerate cells on units, so a trivial field theory.

* `HigherFusion.unitTrans A e`: that map.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The map that sends every cell to the degenerate cell on the image of a point of `X⟨0⟩`. -/
def unitTrans (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (e : (X.obj (0 : ℕ)).Obj) : A ⟶ X where
  app m :=
    { app := fun k => SSet.const (((X.map (SegalGamma.unitHom m)).app k).app (op ⦋0⦌)
        (((X.obj (0 : ℕ)).map (toZero k.unop).op).app (op ⦋0⦌) e))
      naturality := fun k k' f => by
        refine (SSet.comp_const _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
        rw [show (toZero k'.unop).op = (toZero k.unop).op ≫ f from
          Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _), Functor.map_comp]
        exact congrArg SSet.const (ConcreteCategory.congr_hom (congrArg (fun t => t.app (op ⦋0⦌))
          ((X.map (SegalGamma.unitHom m)).naturality f)) _) }
  naturality m m' g := by
    ext k : 2
    refine (SSet.comp_const _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    refine congrArg SSet.const ?_
    rw [show SegalGamma.unitHom m' = SegalGamma.unitHom m ≫ g from
      SegalGamma.hom_zero_ext _ _, Functor.map_comp]
    rfl

/-- At `⟨1⟩` every cell goes to the degenerate cell on the unit. -/
theorem unitTrans_app_one (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (e : (X.obj (0 : ℕ)).Obj)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌) :
    (((unitTrans A e).app (1 : ℕ)).app k).app (op ⦋0⦌) p =
      ((X.obj (1 : ℕ)).map (toZero k.unop).op).app (op ⦋0⦌)
        (objMap (X.map (SegalGamma.unitHom (1 : ℕ))) e) :=
  (const_app_vertex _ _).trans (congrArg (fun t : (X.obj (0 : ℕ)).obj _ ⟶ _ => t.app (op ⦋0⦌) e)
    ((X.map (SegalGamma.unitHom (1 : ℕ))).naturality (toZero k.unop).op))

end HigherFusion

end
