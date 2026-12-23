import Canon.Lemmas.InfinityCat.Descent.CofaceSquares
import Canon.Lemmas.InfinityCat.Descent.LastCoface

/-!
# The chains of first cofaces

The map `[-1] ⟶ [n]` is a composite of first cofaces starting with `[-1] ⟶ [0]`, and the map
`[0] ⟶ [n + 1]` at the greatest element is one of first cofaces of orders with a marked greatest
element, starting with that of `[0]`.  The squares of first and last cofaces join the two chains.

## Main definitions and results

* `InfinityCat.AugDelta.fromPoint`, `InfinityCat.AugDelta.toLast`
* `InfinityCat.LastCoface.toAdd`, `InfinityCat.LastCoface.inclusion_toAdd`
-/

universe u

open CategoryTheory Simplicial SSet Opposite

namespace InfinityCat

namespace AugDelta

/-- A map out of `[-1]` is unique. -/
theorem point_hom_ext {x : AugDelta.{u}} (f g : point ⟶ x) : f = g :=
  ULift.ext _ _ (WithInitial.starInitial.hom_ext _ _)

/-- The map `[-1] ⟶ [n]`. -/
abbrev fromPoint (n : ℕ) : point.{u} ⟶ ofLen n :=
  AsSmall.up.map (WithInitial.starInitial.to _)

/-- The map `[0] ⟶ [n + 1]` at the greatest element. -/
abbrev toLast (n : ℕ) : ofLen.{u} 0 ⟶ ofLen (n + 1) :=
  ofHom (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1)))

theorem toLast_zero : toLast.{u} 0 = ofHom (SimplexCategory.δ (0 : Fin 2)) :=
  hom_ext fun i => by
    obtain rfl := Fin.fin_one_eq_zero i
    rfl

theorem toLast_comp (n : ℕ) :
    toLast.{u} n ≫ ofHom (SimplexCategory.δ (0 : Fin (n + 1 + 2))) = toLast (n + 1) :=
  hom_ext fun _ => rfl

/-- The squares of first and last cofaces commute. -/
theorem δ_zero_comp_δ_last (n : ℕ) :
    ofHom.{u} (SimplexCategory.δ (0 : Fin (n + 2))) ≫
        ofHom (SimplexCategory.δ (Fin.last (n + 1 + 1))) =
      ofHom (SimplexCategory.δ (Fin.last (n + 1))) ≫
        ofHom (SimplexCategory.δ (0 : Fin (n + 1 + 2))) :=
  hom_ext fun i => by
    change ((Fin.last (n + 1 + 1)).succAbove (Fin.succAbove 0 i)).val =
      (Fin.succAbove 0 ((Fin.last (n + 1)).succAbove i)).val
    rw [Fin.succAbove_last_apply, Fin.succAbove_last_apply, Fin.succAbove_zero_apply,
      Fin.succAbove_zero_apply, Fin.val_castSucc, Fin.val_succ, Fin.val_succ, Fin.val_castSucc]

end AugDelta

namespace LastCoface

/-- The order `[n]` with a greatest element adjoined. -/
abbrev addObj (n : ℕ) : AsSmall.{u} TopDelta.{u} := addFunctor.{u}.obj (AsSmall.up.obj ⦋n⦌)

theorem add_app_mk (n : ℕ) :
    add.{u}.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ⦋n⦌ : AsSmall.{u} SimplexCategory)) =
      nerveEquiv.symm (addObj n) :=
  nerveMap_app_mk₀ ..

/-- The map from the order with one element to `[n] ⋆ [0]`. -/
abbrev toAdd (n : ℕ) : AsSmall.up.obj TopDelta.base.{u} ⟶ addObj.{u} n :=
  AsSmall.up.map (TopDelta.ofBase _)

/-- The map from the order with one element lies over the map at the greatest element. -/
theorem inclusion_toAdd (n : ℕ) :
    (forget ≫ AugDelta.inclusion).app _ (nerve.edgeMk (toAdd.{u} n)).edge =
      (nerve.edgeMk (AugDelta.toLast n)).edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine AugDelta.hom_ext (m := 0) (n := n + 1) fun i => ?_
  obtain rfl := Fin.fin_one_eq_zero i
  exact congrArg Fin.val ((TopDelta.ofBase (AsSmall.down.obj (addObj.{u} n))).2)

end LastCoface

end InfinityCat
