import Canon.HigherCat.UnderlyingEm

/-!
# The underlying `E_m`-monoidal structures agree as `m` varies

Restricting the delooped `E_{m+1}`-monoidal structure under a symmetric monoidal
`(∞, k)`-category along `HigherCat.insertIndex` gives the `E_m`-monoidal one, with its unit.

## Main results

* `HigherCat.insertIndex_comp_underlyingEm`, `HigherCat.prod_insertIndex_comp_pointed`.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace HigherCat

open InfinityCat

variable (m k : ℕ)

/-- Putting `⦋1⦌` in does not change the last `k` entries. -/
theorem insertIndex_comp_tailIndex :
    insertIndex m k ⋙ tailIndex (m + 1) k = tailIndex m k := by
  rw [insertIndex, tailIndex, tailIndex, selectIndex_comp]
  exact congrArg selectIndex (funext fun j => by simp)

/-- Putting `⦋1⦌` in does not change the index functor. -/
theorem insertIndex_comp_deloopIndex :
    (insertIndex m k).op ⋙ deloopIndex (m + 1) k = deloopIndex m k := by
  have hlast : (insertIndex m k ⋙ headIndex (m + 1) k) ⋙ Pi.eval _ (Fin.last m) =
      (Functor.const _).obj ⦋1⦌ := by
    rw [insertIndex, headIndex, selectIndex_comp, selectIndex_comp_eval, Option.bind_some,
      Fin.addCases_left, Fin.lastCases_last]
    rfl
  have hhead : insertIndex m k ⋙ headIndex (m + 1) k ⋙ dropLastIndex m = headIndex m k := by
    rw [insertIndex, headIndex, headIndex, dropLastIndex, selectIndex_comp, selectIndex_comp]
    refine congrArg selectIndex (funext fun i => ?_)
    simp only [Option.bind_some, Fin.addCases_left, Fin.lastCases_castSucc]
  have hcut : (insertIndex m k ⋙ headIndex (m + 1) k ⋙ DeltaN.lift.{0} (m + 1)).op ⋙
      DeltaN.cut.{0} (m + 1) = (headIndex m k ⋙ DeltaN.lift.{0} m).op ⋙ DeltaN.cut.{0} m := by
    refine (op_comp_cut_succ (insertIndex m k ⋙ headIndex (m + 1) k) hlast).trans ?_
    exact congrArg (fun Q => (Q ⋙ DeltaN.lift.{0} m).op ⋙ DeltaN.cut.{0} m) hhead
  show Functor.prod'
      (((insertIndex m k ⋙ headIndex (m + 1) k ⋙ DeltaN.lift.{0} (m + 1)).op ⋙
        DeltaN.cut.{0} (m + 1)) ⋙ FinPtd.toGamma.{0})
      (insertIndex m k ⋙ tailIndex (m + 1) k).op =
    Functor.prod'
      (((headIndex m k ⋙ DeltaN.lift.{0} m).op ⋙ DeltaN.cut.{0} m) ⋙ FinPtd.toGamma.{0})
      (tailIndex m k).op
  rw [hcut, insertIndex_comp_tailIndex]

/-- Putting `⦋1⦌` in does not change the unit index. -/
theorem insertIndex_comp_unitIndex :
    (insertIndex m k).op ⋙ unitIndex (m + 1) k = unitIndex m k := by
  exact (show (insertIndex m k).op ⋙ unitIndex (m + 1) k =
      Functor.prod' ((Functor.const _).obj _) (insertIndex m k ⋙ tailIndex (m + 1) k).op from rfl).trans
    (congrArg (fun T => Functor.prod' ((Functor.const (C := SegalGamma) _).obj (0 : ℕ)) (Functor.op T))
      (insertIndex_comp_tailIndex m k))

/-- Putting `⦋1⦌` in does not change the unit. -/
theorem prod_insertIndex_comp_arrowFunctor_deloopIndexUnit :
    (𝟭 (Fin 2)).prod (insertIndex m k).op ⋙ arrowFunctor (deloopIndexUnit (m + 1) k) =
      arrowFunctor (deloopIndexUnit m k) := by
  rw [prod_comp_arrowFunctor]
  refine arrowFunctor.ext (insertIndex_comp_unitIndex m k) (insertIndex_comp_deloopIndex m k) ?_
  ext K : 2
  refine CategoryTheory.Prod.hom_ext (SegalGamma.hom_zero_ext _ _) ?_
  have key : ∀ {X Y : SegalGamma × (Fin k → SimplexCategory)ᵒᵖ} (h : X = Y),
      (eqToHom h).2 = eqToHom (congrArg Prod.snd h) := fun h => by subst h; rfl
  simp only [eqToHom_app, NatTrans.comp_app, prod_comp_snd, key, Functor.whiskerLeft_app]
  exact Eq.symm ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans
    ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl)))

variable {k}

/-- The structure for `m + 1` restricts to the one for `m`. -/
theorem insertIndex_comp_underlyingEm (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} k) :
    (insertIndex m k).op ⋙ underlyingEm (m + 1) C = underlyingEm m C :=
  congrArg (· ⋙ Functor.uncurry.obj C) (insertIndex_comp_deloopIndex m k)

/-- The pointed structure for `m + 1` restricts to the pointed one for `m`. -/
theorem prod_insertIndex_comp_pointed (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} k) :
    (𝟭 (Fin 2)).prod (insertIndex m k).op ⋙ underlyingEm.pointed (m + 1) C =
      underlyingEm.pointed m C :=
  congrArg (· ⋙ Functor.uncurry.obj C) (prod_insertIndex_comp_arrowFunctor_deloopIndexUnit m k)

end HigherCat
