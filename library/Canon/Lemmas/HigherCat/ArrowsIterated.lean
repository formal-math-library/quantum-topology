/-
The arrows between two objects as an iterated homotopy fibre product.
-/
import Canon.Lemmas.Checks.HigherCatHomotopy.MorphismSpace

/-!
# Arrows between two objects as an iterated homotopy fibre product

## Main results

* `HigherCat.NUpleSimplicialSpace.exists_homSpace_iso_iterated`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.NUpleSimplicialSpace

/-- **The arrows from `x` to `y`** are the iterated homotopy fibre product of `{x}`, `X_{1, •}` and
`{y}` over `X_{0, •}`, along the source and the target of an arrow. -/
theorem exists_homSpace_iso_iterated {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (x y : X.Obj) :
    ∃ e : X.homSpace x y ≅ hoPullbackFunctor
        (hoPullbackFunctor.fst (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (X.objPoint x) ≫
          X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) (X.objPoint y),
      e.hom ≫ hoPullbackFunctor.fst _ _ ≫ hoPullbackFunctor.fst _ _ = hoPullbackFunctor.fst _ _ :=
  ⟨Checks.MorphismSpace.homSpaceIso X x y, NatTrans.ext <| funext fun k =>
    show Checks.MorphismSpace.toIterated _ _ _ _ ≫ hoPullback.fst _ _ ≫ hoPullback.fst _ _ = _ by
      rw [Checks.MorphismSpace.toIterated, hoPullback.mk_fst_assoc, hoPullback.mk_fst]
      rfl⟩

end HigherCat.NUpleSimplicialSpace
