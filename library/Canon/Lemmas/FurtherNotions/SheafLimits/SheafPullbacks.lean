import Canon.DerivedGeometry.QCohFunctor
import Canon.Lemmas.FurtherNotions.SheafLimits.SheafMaps

/-!
# Pullbacks of families of modules

A simplex of maps of prestacks from `Z` to `Y` pulls the sheaves on `Y` back to `Z`.  The family of
modules of the pullback at a dg point of `Z` is that of the sheaf at its image.

## Main results

* `FurtherNotions.SheafLimits.modulesOf_app_of_eq`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat DerivedGeometry DerivedGeometry.Prestack
open SimplicialCategory (sHom sHomComp)

noncomputable section

namespace FurtherNotions.SheafLimits

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y Z : Prestack k} {T T' : SSet.{u + 1}}

/-- The modules of a map to the sheaves, by elements. -/
theorem modulesOf_app (H : T ⟶ sheafModule Y) {m : SimplexCategoryᵒᵖ}
    (y : (dgPoints Y : SSet.{u + 1}).obj m) (t : (Δ[1] : SSet.{u + 1}).obj m) (c : T.obj m) :
    (modulesOf H).app m (y, (t, c)) =
      (((((pullback.fst _ _ ≫ selfModule.arrow (qcohProj Y) : sheafModule Y ⟶ _).app m
        (H.app m c)).app m (𝟙 m) t).1.1).app m (𝟙 m) y) :=
  rfl

/-- **The modules of a pulled back map to the sheaves.** -/
theorem modulesOf_app_of_eq {H : T ⟶ sheafModule Y} {H' : T' ⟶ sheafModule Z}
    {n m : SimplexCategoryᵒᵖ} {g : (sHom Z Y).obj n} {θ : n ⟶ m} {c : T.obj m} {c' : T'.obj m}
    (h : H'.app m c' = ((sheafMaps Z Y).app n g).1.app m θ (H.app m c))
    (y : (dgPoints Z : SSet.{u + 1}).obj m) (t : (Δ[1] : SSet.{u + 1}).obj m) :
    (modulesOf H').app m (y, (t, c')) =
      (modulesOf H).app m (((dgPointsSHom Z Y).app n g).app m θ y, (t, c)) := by
  rw [modulesOf_app, modulesOf_app, h]
  let σ : (functorModule.linearMaps (qcohProj Y) (qcohProj Z) (pullback (toPoint Y))
      (pullback (toPoint Z)) : SSet.{u + 1}).obj m :=
    (functorModule.linearMaps _ _ _ _ : SSet.{u + 1}).map θ
      ((Subcomplex.lift (LinearSheaves.pullbackTuples Z Y)
        (LinearSheaves.range_pullbackTuples_le Z Y)).app n g)
  have e := functorModule.arrow_action (H.app m c) σ
  have h₁ : ((sheafMaps Z Y).app n g).1.app m θ (H.app m c) =
      (functorModule.action _ _ _ _).app m (H.app m c, σ) := rfl
  rw [h₁]
  refine (congrArg (fun a => (((Functor.HomObj.app a m (𝟙 m) t).1.1).app m (𝟙 m) y)) e).trans ?_
  have h₂ : ((dgPointsSHom Z Y).app n g).app m θ y =
      ((dgPointsSHom Z Y).app m ((sHom Z Y).map θ g)).app m (𝟙 m) y :=
    congrArg (fun f => ((dgPointsSHom Z Y).app n g).app m f y) (Category.comp_id θ).symm
  rw [h₂]
  rfl

end FurtherNotions.SheafLimits

end
