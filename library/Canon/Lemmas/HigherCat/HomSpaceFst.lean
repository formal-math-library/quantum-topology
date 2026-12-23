/-
Cells under the points of the space of arrows.
-/
import Canon.HigherCat.HomSpace
import Canon.Lemmas.HigherCat.PathSpace
import Canon.Lemmas.HigherCat.SegalInverse

/-!
# Cells under arrows

A point of the space of arrows from `x` to `y` lies over a cell of the whole space, whose ends are
joined to the degenerate images of `x` and `y`; the cell under the identity arrow of `x` is the
degenerate image of `x`.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.homSpaceFst`

## Main statements

* `HigherCat.NUpleSimplicialSpace.π₀_mk_source_homSpaceFst`,
  `HigherCat.NUpleSimplicialSpace.π₀_mk_target_homSpaceFst`: the ends.
* `HigherCat.NUpleSimplicialSpace.homSpaceFst_idHom`,
  `HigherCat.NUpleSimplicialSpace.homSpaceFst_idHom_toZero`: the identity arrow.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.NUpleSimplicialSpace

variable {m : ℕ} (X : NUpleSimplicialSpace.{u} (m + 1)) (x y : X.Obj)

/-- The cell of multi-index `(1, k)` under a point of the space of arrows. -/
noncomputable def homSpaceFst (k : Fin m → SimplexCategory) :
    (X.homSpace x y).obj (op k) ⟶ X.obj (op ((consFunctor m).obj (⦋1⦌, k))) :=
  hoPullback.fst _ _

/-- The cell under an arrow commutes with the maps of multi-indices. -/
theorem map_comp_homSpaceFst {k k' : Fin m → SimplexCategory} (g : k' ⟶ k) :
    (X.homSpace x y).map g.op ≫ X.homSpaceFst x y k' =
      X.homSpaceFst x y k ≫ X.map ((consFunctor m).map
        ((𝟙 ⦋1⦌, g) : ((⦋1⦌, k') : SimplexCategory × (Fin m → SimplexCategory)) ⟶ (⦋1⦌, k))).op :=
  hoPullback.map_fst _ _ _ (NatTrans.naturality _ _).symm (NatTrans.naturality _ _).symm

/-- The cell under an arrow commutes with the maps of multi-indices, at a point. -/
theorem homSpaceFst_map {k k' : Fin m → SimplexCategory} (g : k' ⟶ k)
    (s : ((X.homSpace x y).obj (op k)) _⦋0⦌) :
    (X.homSpaceFst x y k').app (op ⦋0⦌) (((X.homSpace x y).map g.op).app (op ⦋0⦌) s) =
      (X.map ((consFunctor m).map ((𝟙 ⦋1⦌, g) :
          ((⦋1⦌, k') : SimplexCategory × (Fin m → SimplexCategory)) ⟶ (⦋1⦌, k))).op).app (op ⦋0⦌)
        ((X.homSpaceFst x y k).app (op ⦋0⦌) s) :=
  congrArg (fun φ => φ.app (op ⦋0⦌) s) (X.map_comp_homSpaceFst x y g)

/-- The source of the cell under a point of the space of arrows from `x` to `y` is joined to the
degenerate image of `x`. -/
theorem π₀_mk_source_homSpaceFst (k : Fin m → SimplexCategory)
    (a : ((X.homSpace x y).obj (op k)) _⦋0⦌) :
    SSet.π₀.mk ((X.map ((consFunctor m).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, 𝟙 k) :
        ((⦋0⦌, k) : SimplexCategory × (Fin m → SimplexCategory)) ⟶ (⦋1⦌, k))).op).app (op ⦋0⦌)
          ((X.homSpaceFst x y k).app (op ⦋0⦌) a)) =
      SSet.π₀.mk ((X.map (toZero ((consFunctor m).obj (⦋0⦌, k))).op).app (op ⦋0⦌) x) := by
  have h := congrArg (SSet.mapπ₀ (fst _ _)) (hoPullback.π₀_mk_app_fst_eq _ _ a)
  refine (SSet.mapπ₀_mk _ _).symm.trans (h.trans ((SSet.mapπ₀_mk _ _).trans ?_))
  refine congrArg SSet.π₀.mk ?_
  exact const_app_vertex (K := Δ[0]) _ ((hoPullback.snd _ _).app (op ⦋0⦌) a)

/-- The target of the cell under a point of the space of arrows from `x` to `y` is joined to the
degenerate image of `y`. -/
theorem π₀_mk_target_homSpaceFst (k : Fin m → SimplexCategory)
    (a : ((X.homSpace x y).obj (op k)) _⦋0⦌) :
    SSet.π₀.mk ((X.map ((consFunctor m).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, 𝟙 k) :
        ((⦋0⦌, k) : SimplexCategory × (Fin m → SimplexCategory)) ⟶ (⦋1⦌, k))).op).app (op ⦋0⦌)
          ((X.homSpaceFst x y k).app (op ⦋0⦌) a)) =
      SSet.π₀.mk ((X.map (toZero ((consFunctor m).obj (⦋0⦌, k))).op).app (op ⦋0⦌) y) := by
  have h := congrArg (SSet.mapπ₀ (snd _ _)) (hoPullback.π₀_mk_app_fst_eq _ _ a)
  refine (SSet.mapπ₀_mk _ _).symm.trans (h.trans ((SSet.mapπ₀_mk _ _).trans ?_))
  refine congrArg SSet.π₀.mk ?_
  exact const_app_vertex (K := Δ[0]) _ ((hoPullback.snd _ _).app (op ⦋0⦌) a)

/-- The cell under the identity arrow of `x` is the degenerate image of `x`. -/
theorem homSpaceFst_idHom :
    (X.homSpaceFst x x (zeroIndex m)).app (op ⦋0⦌) (X.idHom x) =
      (X.map ((consFunctor m).map ((SimplexCategory.σ 0, 𝟙 _) :
        ((⦋1⦌, zeroIndex m) : SimplexCategory × (Fin m → SimplexCategory)) ⟶
          (⦋0⦌, zeroIndex m))).op).app (op ⦋0⦌)
        ((X.map (toZero ((consFunctor m).obj (⦋0⦌, zeroIndex m))).op).app (op ⦋0⦌) x) := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  unfold homSpaceFst
  erw [hoPullback.lift_fst, SSet.yonedaEquiv_comp]
  exact congrArg _ (SSet.yonedaEquiv_const _)

/-- The cell under the identity arrow of `x` is the image of `x` at the index of 1-morphisms. -/
theorem homSpaceFst_idHom_toZero :
    (X.homSpaceFst x x (zeroIndex m)).app (op ⦋0⦌) (X.idHom x) =
      (X.map (toZero ((consFunctor m).obj (⦋1⦌, zeroIndex m))).op).app (op ⦋0⦌) x := by
  refine (X.homSpaceFst_idHom x).trans ?_
  rw [hom_zeroIndex_ext (toZero ((consFunctor m).obj (⦋1⦌, zeroIndex m)))
    ((consFunctor m).map ((SimplexCategory.σ 0, 𝟙 _) : ((⦋1⦌, zeroIndex m) :
      SimplexCategory × (Fin m → SimplexCategory)) ⟶ (⦋0⦌, zeroIndex m)) ≫ toZero _),
    op_comp, X.map_comp]
  rfl

end HigherCat.NUpleSimplicialSpace
