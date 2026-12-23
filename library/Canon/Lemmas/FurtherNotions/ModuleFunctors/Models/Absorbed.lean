import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.InfinityCat.LinearTransform.EdgeFamilies
import Canon.Lemmas.FurtherNotions.ModuleFunctors.Models.AbsorptionArrows

/-!
# Absorbing the objects of a module

Let `s : N ⟶ N(finite sets with a base and a marked point)` be a coCartesian fibration.  Transported
along absorption, the first vertices of the simplices of `N` go to objects of the restriction of `N`
along the cut functor.

## Main definitions and results

* `FurtherNotions.exists_absorbing`
* `FurtherNotions.absorbed`
* `FurtherNotions.isCoCartesianEdge_absorbed`
* `FurtherNotions.restrictedArrows`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.FirstVertex MonoidalClosed Limits

noncomputable section

namespace FurtherNotions

/-- The map of categories of simplices of a composite. -/
theorem elementsMap_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    elementsMap (f ≫ g) = elementsMap f ≫ elementsMap g :=
  rfl

variable {N : SSet.{u}} {s : N ⟶ NMarked.{u} Unit}

/-- Transport along absorption, as a family of coCartesian arrows. -/
theorem exists_absorbing (hs : IsCoCartesianFibration s) :
    ∃ H : nerve N.Elements ⟶ (ihom (Δ[1] : SSet.{u})).obj N,
      H ≫ (ihom (Δ[1] : SSet.{u})).map s = elementsMap s ≫ absorptionArrows ∧
        H ≫ arrowEnd N 0 = firstVertex N ∧ ∀ x, IsCoCartesianEdge s (ihomEdge (H.app _ x)) := by
  obtain ⟨H, -, hs, h₀, hc⟩ := hs.exists_edges (⊥ : (nerve N.Elements).Subcomplex).ι
    (elementsMap s ≫ absorptionArrows) (firstVertex N) (Subcomplex.isInitialBot.to _)
    (by rw [Category.assoc, absorptionArrows_start, firstVertex_naturality])
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _) fun x => x.2.elim
  exact ⟨H, hs, h₀, hc⟩

variable {H : nerve N.Elements ⟶ (ihom (Δ[1] : SSet.{u})).obj N}
  (hH : H ≫ (ihom (Δ[1] : SSet.{u})).map s = elementsMap s ≫ absorptionArrows)

/-- The objects that absorption goes to, in the restriction along the cut functor. -/
def absorbed : nerve N.Elements ⟶ commutativeModuleRestriction s :=
  pullback.lift (H ≫ arrowEnd N 1) (reversedShapes N) (by
    rw [Category.assoc, ← map_arrowEnd, reassoc_of% hH, absorptionArrows_finish,
      reassoc_of% elementsMap_reversedShapes s])

/-- The objects that absorption goes to, in the module. -/
@[reassoc]
theorem absorbed_fst : absorbed hH ≫ pullback.fst s NMarked.cut = H ≫ arrowEnd N 1 :=
  pullback.lift_fst _ _ _

/-- The interval of an object that absorption goes to is that of the dimension. -/
@[reassoc]
theorem absorbed_snd : absorbed hH ≫ pullback.snd s NMarked.cut = reversedShapes N :=
  pullback.lift_snd _ _ _

/-- Absorption keeps coCartesian edges. -/
theorem isCoCartesianEdge_absorbed (hs : IsCoCartesianFibration s)
    (h₀ : H ≫ arrowEnd N 0 = firstVertex N) (hc : ∀ x, IsCoCartesianEdge s (ihomEdge (H.app _ x)))
    {e : (nerve N.Elements) _⦋1⦌} (he : IsCoCartesianEdge s ((firstVertex N).app _ e)) :
    IsCoCartesianEdge (pullback.snd s NMarked.cut) ((absorbed hH).app _ e) := by
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback s NMarked.cut) ?_
  have hend : ∀ i : Fin 2, SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm i))
      (𝟙 Δ[1]) ≫ uncurry (SSet.yonedaEquiv.symm e ≫ H)) = (H ≫ arrowEnd N i).app _ e := fun i => by
    rw [InfinityCat.lift_const_uncurry, Category.assoc, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
  have : Quasicategory (NMarked.{u} Unit) :=
    inferInstanceAs (Quasicategory (nerve (MarkedFin.{u} Unit)))
  rw [← NatTrans.comp_app_apply, absorbed_fst, ← hend 1]
  exact isCoCartesianEdge_of_square hs.1 _ (by rw [hend 0, h₀]; exact he) fun j => by
    rw [← ihomEdge_app]
    exact hc _

include hH in
/-- The arrows of absorption and those of the last vertices lie over the same marked sets. -/
theorem elementsMap_comp_arrows :
    (elementsMap (pullback.fst s NMarked.cut) ≫ H) ≫ (ihom (Δ[1] : SSet.{u})).map s =
      (elementsMap (pullback.snd s NMarked.cut) ≫ lastVerticesArrows) ≫
        (ihom (Δ[1] : SSet.{u})).map NMarked.cut := by
  rw [Category.assoc, hH, ← Category.assoc, ← elementsMap_comp, pullback.condition,
    elementsMap_comp, Category.assoc, Category.assoc, lastVerticesArrows_map]

/-- Over the intervals, the arrows of absorption come from the last vertices. -/
def restrictedArrows : nerve (commutativeModuleRestriction s).Elements ⟶
    (ihom (Δ[1] : SSet.{u})).obj (commutativeModuleRestriction s) :=
  curry (pullback.lift (uncurry (elementsMap (pullback.fst s NMarked.cut) ≫ H))
    (uncurry (elementsMap (pullback.snd s NMarked.cut) ≫ lastVerticesArrows)) (by
      rw [← uncurry_natural_right, ← uncurry_natural_right, elementsMap_comp_arrows hH]))

/-- The arrows in the module. -/
theorem restrictedArrows_fst :
    restrictedArrows hH ≫ (ihom (Δ[1] : SSet.{u})).map (pullback.fst s NMarked.cut) =
      elementsMap (pullback.fst s NMarked.cut) ≫ H := by
  rw [restrictedArrows, ← curry_natural_right, pullback.lift_fst, curry_uncurry]

/-- The arrows in the intervals. -/
theorem restrictedArrows_snd :
    restrictedArrows hH ≫ (ihom (Δ[1] : SSet.{u})).map (pullback.snd s NMarked.cut) =
      elementsMap (pullback.snd s NMarked.cut) ≫ lastVerticesArrows := by
  rw [restrictedArrows, ← curry_natural_right, pullback.lift_snd, curry_uncurry]

/-- The arrows start at the first vertices. -/
theorem restrictedArrows_start (h₀ : H ≫ arrowEnd N 0 = firstVertex N) :
    restrictedArrows hH ≫ arrowEnd _ 0 = firstVertex _ := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, ← map_arrowEnd, ← Category.assoc, restrictedArrows_fst, Category.assoc, h₀,
      firstVertex_naturality]
  · rw [Category.assoc, ← map_arrowEnd, ← Category.assoc, restrictedArrows_snd, Category.assoc,
      lastVerticesArrows_start, firstVertex_naturality]

/-- The arrows end at the objects that absorption goes to. -/
theorem restrictedArrows_finish :
    restrictedArrows hH ≫ arrowEnd _ 1 =
      elementsMap (pullback.fst s NMarked.cut) ≫ absorbed hH := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, ← map_arrowEnd, ← Category.assoc, restrictedArrows_fst, Category.assoc,
      Category.assoc, absorbed_fst]
  · rw [Category.assoc, ← map_arrowEnd, ← Category.assoc, restrictedArrows_snd, Category.assoc,
      Category.assoc, absorbed_snd, lastVerticesArrows_finish, elementsMap_reversedShapes,
      elementsMap_reversedShapes]

/-- The arrows over the intervals are coCartesian. -/
theorem isCoCartesianEdge_restrictedArrows (hc : ∀ x, IsCoCartesianEdge s (ihomEdge (H.app _ x)))
    (x : (nerve (commutativeModuleRestriction s).Elements) _⦋0⦌) :
    IsCoCartesianEdge (pullback.snd s NMarked.cut) (ihomEdge ((restrictedArrows hH).app _ x)) := by
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback s NMarked.cut) ?_
  rw [← ihomEdge_map_app, ← NatTrans.comp_app_apply, restrictedArrows_fst]
  exact hc _

end FurtherNotions
