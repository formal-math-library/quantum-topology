import Canon.HigherCat.Pointed
import Canon.Lemmas.HigherCat.WalkingCellBoundary
import Canon.Lemmas.HigherFusion.Condensation.FibreSquare

/-!
# Endomorphisms as maps out of the walking cell

The `k`-endomorphisms of an object are the homotopy coherent natural transformations out of the
`k`-cube that are constant on its boundary.  The walking `k`-cell may take the place of the cube.

## Main results

* `HigherCat.exists_kEnd_of_walkingCell`
-/

universe u

open CategoryTheory Opposite Simplicial HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace HigherCat

variable {N : ℕ}

/-- **Endomorphisms**: the cube and the walking cell have the same transformations that are constant
on the boundary. -/
theorem exists_kEnd_of_walkingCell {G : NUpleSimplicialSpace.{u} N}
    (hG : ∀ d, SSet.KanComplex (G.obj d)) (k : ℕ) (y : G.Obj) :
    ∃ m : hoPullback (coherentNat.res (walkingCellBoundary.{u} N k).ι G)
        (SSet.const (coherentNat.ofNatTrans (NUpleSimplicialSpace.constAt _ y)) : Δ[0] ⟶ _) ⟶
          kEnd k G y, IsWeakEquivalence m ∧
      m ≫ kEnd.toCell k G y = hoPullback.fst _ _ ≫
        coherentNat.evalAt (F := walkingCell.{u} N k ⋙ discrete)
          (op (cellIndex N k)) (ULift.up (Quot.mk _ (𝟙 (cellIndex N k)))) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have : ∀ d, Mono ((representableBoundaryι.{u} (cellIndex N k)).app d) :=
    coherentNat.mono_whiskerRight_discrete (representableBoundaryPresheaf.{u} (cellIndex N k)).ι
      fun _ => Subtype.val_injective
  have : Fibration (coherentNat.precomp (representableBoundaryι.{u} (cellIndex N k)) G) :=
    coherentNat.fibration_precomp_of_mono _ hG
  have := coherentNat.kanComplex_of_kanComplex
    (F := (walkingCellBoundary.{u} N k).toFunctor ⋙ discrete) hG
  have := coherentNat.kanComplex_of_kanComplex
    (F := representableBoundary.{u} (cellIndex N k)) hG
  let c : Δ[0] ⟶ coherentNat ((walkingCellBoundary.{u} N k).toFunctor ⋙ discrete) G :=
    SSet.const (coherentNat.ofNatTrans (NUpleSimplicialSpace.constAt _ y))
  have e : c ≫ coherentNat.res (cubeBoundaryToCell N k) G =
      SSet.const (coherentNat.ofNatTrans ((representableBoundary.{u} (cellIndex N k)).constAt y)) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const ((coherentNat.precomp_ofNatTrans _ _).trans
      (congrArg coherentNat.ofNatTrans (NUpleSimplicialSpace.comp_constAt _ y))))
  have key := HigherFusion.Condensation.isWeakEquivalence_hoPullback_map_of_isPullback
    (X := coherentNat (representable.{u} (cellIndex N k)) G)
    (Z := coherentNat (representableBoundary.{u} (cellIndex N k)) G)
    (f := coherentNat.precomp (representableBoundaryι.{u} (cellIndex N k)) G)
    (isPullback_res_cube G) c
  have key' : ∀ z (hz : c ≫ coherentNat.res (cubeBoundaryToCell N k) G = z),
      IsWeakEquivalence (hoPullback.map (f := coherentNat.res (walkingCellBoundary N k).ι G)
        (g := c) (f' := coherentNat.precomp (representableBoundaryι.{u} (cellIndex N k)) G)
        (g' := z) (coherentNat.res (cubeToCell N k) G) (𝟙 _)
        (coherentNat.res (cubeBoundaryToCell N k) G) (isPullback_res_cube G).w.symm
        (hz.trans (Category.id_comp _).symm)) := by
    rintro _ rfl
    exact key
  refine ⟨_, key' _ e, ?_⟩
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ coherentNat.evalAt
    (F := representable.{u} (cellIndex N k)) (op (cellIndex N k)) (ULift.up (𝟙 _)))
      (hoPullback.map_fst _ _ _ _ _)).trans ((Category.assoc _ _ _).trans
        (congrArg (hoPullback.fst _ _ ≫ ·) (coherentNat.precomp_evalAt _ _ _))))

end HigherCat
