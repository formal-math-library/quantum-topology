import Canon.HigherCat.Gamma
import Canon.Lemmas.HigherCat.Discrete

/-!
# The points of a `Γ`-object

The vertices of the spaces of a functor from Segal's category `Γ` to multiple simplicial spaces,
without their paths.

## Main definitions

* `HigherCat.points X`: the vertices of the spaces of `X`, as discrete spaces.
* `HigherCat.points.inclusion X`: their inclusion into `X`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace HigherCat

variable {n : ℕ} (X : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- The vertices of the spaces of a `Γ`-object, without their paths. -/
abbrev points : SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  X ⋙ (Functor.whiskeringRight _ _ _).obj ((evaluation _ _).obj (op ⦋0⦌) ⋙ discrete)

/-- The inclusion of the vertices. -/
def points.inclusion : points X ⟶ X where
  app k :=
    { app := fun K =>
        { app := fun Δ => ((X.obj k).obj K).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
          naturality := fun _ _ f => (Category.id_comp _).trans
            (((X.obj k).obj K).map_comp (SimplexCategory.const _ ⦋0⦌ 0).op f) }
      naturality := fun _ _ f => by
        ext n x
        exact (NatTrans.naturality_apply ((X.obj k).map f) _ x).symm }
  naturality _ _ f := by
    ext K n x
    exact (NatTrans.naturality_apply ((X.map f).app K) _ x).symm

/-- The inclusion of the vertices is the identity on vertices. -/
theorem points.inclusion_app (k : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (x : ((X.obj k).obj K) _⦋0⦌) :
    (((points.inclusion X).app k).app K).app (op ⦋0⦌) x = x := by
  change ((X.obj k).obj K).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- No path joins two different vertices. -/
theorem points.injective_mk (k : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Function.Injective fun x : (((points X).obj k).obj K) _⦋0⦌ => SSet.π₀.mk x :=
  fun _ _ h => (π₀DiscreteEquiv _).congr_arg h

end HigherCat
