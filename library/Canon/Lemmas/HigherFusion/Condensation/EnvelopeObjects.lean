import Canon.HigherFusion.Condensation.Envelope

/-!
# Objects of the monads and bimodules

The strings of bimodules have at every multi-index an object for each vertex of the first
direction, so a monad of bimodules has an underlying object, and the condensation envelope of an
empty category is empty.

## Main results

* `HigherFusion.stringsObj`: the object `X_j` of the strings.
* `HigherFusion.underlyingObj`: the object underlying a monad.
* `HigherFusion.IsCondensationEnvelope.isEmpty_obj`: an envelope of an empty category is empty.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

namespace HigherFusion

open HigherCat HigherCat.NUpleSimplicialSpace

variable {n : ℕ}

/-- The object `X_j` of the strings at `k`. -/
noncomputable def stringsObj (k : Fin (n + 1) → SimplexCategory) (j : ((vertexPoints.{u} n).obj
    k).Obj) :
    ((walkingBimoduleStrings.{u} n).obj k).Obj :=
  ⟨objMap ((bimoduleShapeX n ≫ walkingChainsUnit.{u} n).app k) j, fun v => by
    rw [hom_zeroIndex_ext v (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    exact mem_componentsSubcomplex_zero.2 ⟨j, rfl⟩⟩

/-- The object underlying a monad: its value at the object `X` of the strings. -/
noncomputable def underlyingObj (C : NUpleSimplicialSpace.{u} (n + 1))
    (φ : (monadsAndBimodules C).Obj) : C.Obj :=
  (coherentNat.evalAt (op (zeroIndex (n + 1)))
    (stringsObj (zeroIndex (n + 1)) ⟨0⟩)).app (op ⦋0⦌) φ

/-- There are no monads in an n-uple simplicial space without objects. -/
theorem isEmpty_monadsAndBimodules_obj {C : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsEmpty C.Obj) : IsEmpty (monadsAndBimodules C).Obj :=
  ⟨fun φ => h.elim (underlyingObj C φ)⟩

/-- The collapse carries the objects `X_j` to the points `j` of the cell. -/
theorem bimoduleShapeX_walkingChainsUnit_collapse :
    bimoduleShapeX n ≫ (walkingChainsUnit.{u} n) ≫
        (walkingChainsCollapse.{u} n) = pushout.inr _ _ ≫ walkingCellsUnit.{u} n := by
  rw [(walkingChainsCollapse_unit.{u} n), bimoduleShapeX, bimoduleShapeCollapse]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (pointsAt n _ ≫ ·) (pushout.inr_desc_assoc _ _ _ _)).trans ?_
  refine ((congrArg (pointsAt n _ ≫ ·) (Category.assoc _ _ _)).trans
    (Category.assoc _ _ _).symm).trans ?_
  exact (congrArg (· ≫ _) (pointsAt_pointsSnd n _)).trans (Category.id_comp _)

/-- The monad that a functor `φ` out of the free cells gives has as underlying object the value
of `φ` at the point of the cell. -/
theorem underlyingObj_identityMonads (C : NUpleSimplicialSpace.{u} (n + 1))
    (φ : (mapsFrom (walkingCells.{u} n) C).Obj) :
    underlyingObj C (objMap (identityMonads C) φ) =
      (coherentNat.evalAt (op (zeroIndex (n + 1)))
        (objMap ((pushout.inr _ _ ≫ walkingCellsUnit.{u} n).app (zeroIndex (n + 1))) ⟨0⟩)).app (op
            ⦋0⦌) φ := by
  rw [← bimoduleShapeX_walkingChainsUnit_collapse]
  exact congrArg (fun t => t.app (op ⦋0⦌) φ) (coherentNat.precomp_evalAt (G := C)
    (((walkingBimoduleStringsι.{u} n) ≫ walkingChainsCollapse.{u} n).app (zeroIndex (n + 1))) (op
        (zeroIndex (n + 1)))
    (stringsObj (zeroIndex (n + 1)) ⟨0⟩))

/-- The path components of the objects, as a functor on the homotopy category. -/
noncomputable def hoObjects (N : ℕ) :
    (HigherCat.levelwiseWeakEquivalences.{u} N).Localization ⥤ Type u :=
  Localization.Construction.lift
    (ObjectProperty.ι _ ⋙ (evaluation _ _).obj (op (zeroIndex N)) ⋙ SSet.π₀Functor)
    fun _ _ _ hf => (isIso_iff_bijective _).2 (hf _).bijective_mapπ₀

/-- The condensation envelope of an (∞,n+1)-category without objects has no objects. -/
theorem IsCondensationEnvelope.isEmpty_obj {C K : InftyNCat.{u} (n + 1)}
    {ι : (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj C ⟶
      (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K}
    (h : IsCondensationEnvelope ι) (hC : IsEmpty C.space.Obj) : IsEmpty K.space.Obj := by
  obtain ⟨-, T, c, e, hc, -⟩ := h
  refine ⟨fun x => ?_⟩
  have y : SSet.π₀ (T.space.obj (op (zeroIndex (n + 1)))) :=
    (hoObjects (n + 1)).map e.inv (SSet.π₀.mk x)
  obtain ⟨t, -⟩ := SSet.π₀.mk_surjective y
  obtain ⟨φ, -⟩ := hc.2.2.1 t
  exact (isEmpty_monadsAndBimodules_obj hC).elim φ

end HigherFusion
