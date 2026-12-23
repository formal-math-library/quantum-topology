import Canon.Lemmas.HigherCat.ClosedCells

/-!
# Naturality of the loopings as closed cells

The map from the iterated looping at the image of an object to the closed cells is natural in
commuting squares: on loops at the unit, the map of closed cells induced by a map of functors
out of Segal's category is the induced map of iterated loopings.

## Main results

* `HigherCat.NUpleSimplicialSpace.loopToRel_comp_relLoopingMap`: the naturality.
* `HigherCat.closedCells.ofLoop_comp_closedCellsMap`: the case of functors out of `Γ`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ}

/-- A map of multisimplicial spaces carries the identity arrow of an object of the space of
arrows `U_{1, •}` to that of its image. -/
theorem objMap_idArrow {U V : NUpleSimplicialSpace.{u} (n + 1)} (f : U ⟶ V) (e : U.Obj) :
    objMap ((curryMap f).app (op ⦋1⦌)) (U.idArrow e) = V.idArrow (objMap f e) := by
  unfold idArrow
  refine (SSet.yonedaEquiv_comp _
    (((curryMap f).app (op ⦋1⦌)).app (op (zeroIndex n)))).symm.trans ?_
  congr 1
  have h₁ := congrArg (fun t => t.app (op (zeroIndex n))) (curryMap_naturality f
    (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌).op)
  have h₂ := congrArg (fun t => t.app (op (zeroIndex n))) (objPoint_comp_curryMap f e)
  exact (Category.assoc _ _ _).trans
    (((congrArg ((U.objPoint e).app (op (zeroIndex n)) ≫ ·) h₁).trans
      (Category.assoc _ _ _).symm).trans
      (congrArg (· ≫ (V.curry.σ 0).app (op (zeroIndex n))) h₂))

/-- The map from the loopings at the image of an object of `U` to the closed cells relative to
`u : U ⟶ X` is natural in the map `u`. -/
theorem loopToRel_comp_relLoopingMap :
    ∀ (k : ℕ) {n : ℕ} {U X U' X' : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X) (u' : U' ⟶ X')
      (a : U ⟶ U') (b : X ⟶ X') (w : u ≫ b = a ≫ u') {e : U.Obj} {e' : U'.Obj}
      (_ : objMap a e = e') (h : objMap b (objMap u e) = objMap u' e'),
      loopToRel k u e ≫ relLoopingMap k a b w = iteratedLoopingMap k b h ≫ loopToRel k u' e'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
      (Category.id_comp _).trans (Category.comp_id _).symm
  | k + 1, _, U, X, U', X', u, u', a, b, w, e, e', he, h => by
      subst he
      have hsq : homSpaceMapOfEq b h h ≫ homSpaceToRelHom u' (objMap a e) (objMap a e) =
          homSpaceToRelHom u e e ≫ relHomMap a b w := by
        refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · refine (Category.id_comp _).trans ?_
          ext : 1 <;> simp [objPoint_comp_curryMap]
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
      have h₁ : objMap (homSpaceMapOfEq b h h ≫ homSpaceToRelHom u' (objMap a e) (objMap a e))
          (X.idHom (objMap u e)) = objMap (relUnit u') (U'.idArrow (objMap a e)) :=
        (congrArg (objMap (homSpaceToRelHom u' _ _)) (objMap_homSpaceMapOfEq_idHom b h)).trans
          (objMap_homSpaceToRelHom_idHom u' _)
      have h₂ : objMap (relHomMap a b w) (objMap (relUnit u) (U.idArrow e)) =
          objMap (relUnit u') (U'.idArrow (objMap a e)) :=
        (congrArg (fun s => objMap s (U.idArrow e)) (relUnit_comp_relHomMap a b w)).trans
          (congrArg (objMap (relUnit u')) (objMap_idArrow a e))
      have h₃ : objMap (homSpaceToRelHom u e e ≫ relHomMap a b w) (X.idHom (objMap u e)) =
          objMap (relUnit u') (U'.idArrow (objMap a e)) :=
        (congrArg (objMap (relHomMap a b w)) (objMap_homSpaceToRelHom_idHom u e)).trans h₂
      have hc := (iteratedLoopingMap_comp k (homSpaceMapOfEq b h h)
          (homSpaceToRelHom u' (objMap a e) (objMap a e)) (objMap_homSpaceMapOfEq_idHom b h)
          (objMap_homSpaceToRelHom_idHom u' _) h₁).symm.trans
        ((iteratedLoopingMap_congr k hsq h₁ h₃).trans
          (iteratedLoopingMap_comp k (homSpaceToRelHom u e e) (relHomMap a b w)
            (objMap_homSpaceToRelHom_idHom u e) h₂ h₃))
      have ih := loopToRel_comp_relLoopingMap k (relUnit u) (relUnit u')
        ((curryMap a).app (op ⦋1⦌)) (relHomMap a b w) (relUnit_comp_relHomMap a b w)
        (objMap_idArrow a e) h₂
      calc _ = iteratedLoopingMap k (homSpaceToRelHom u e e) (objMap_homSpaceToRelHom_idHom u e) ≫
            loopToRel k (relUnit u) (U.idArrow e) ≫ relLoopingMap k ((curryMap a).app (op ⦋1⦌))
              (relHomMap a b w) (relUnit_comp_relHomMap a b w) := Category.assoc _ _ _
        _ = _ := by
          rw [ih, ← Category.assoc, ← hc, Category.assoc]
          rfl

end NUpleSimplicialSpace

open NUpleSimplicialSpace

/-- On the loops at the unit the map of closed cells induced by a map `α` of functors out of
Segal's category is the map of iterated loopings induced by `α`. -/
theorem closedCells.ofLoop_comp_closedCellsMap {n : ℕ} (k : ℕ)
    {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (α : A ⟶ A') {e : (A.obj (0 : ℕ)).Obj}
    {e' : (A'.obj (0 : ℕ)).Obj} (he : objMap (α.app (0 : ℕ)) e = e') :
    closedCells.ofLoop k A e ≫ closedCellsMap k α =
      iteratedLoopingMap k (α.app (1 : ℕ)) (objMap_app_gammaBase_of_eq α he (1 : ℕ)) ≫
        closedCells.ofLoop k A' e' :=
  loopToRel_comp_relLoopingMap k _ _ _ _ (α.naturality _) he _

end HigherCat
