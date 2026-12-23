/-
Functors between homotopy categories on points.
-/
import Canon.CobordismLurie.HomotopyBicategory.Proofs.FirstHoCatPoint
import Canon.Lemmas.Links3.Proofs.HigherCategory.CompositionFunctor
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.PartObjects

/-!
# Functors between homotopy categories on points

The proofs take as homotopy category of a Segal space the points of the space with the path
components of the spaces of arrows.  The official homotopy category of a Segal space, which is
given by generators and relations, is equivalent to it.

## Main definition and results

* `Published3.Links.PointCategory.segalToPoints`: the functor from the official homotopy category
  to the one on points, an equivalence.
* `Published3.Links.PointCategory.map_comp_toPoints`: the functors of a map of Segal spaces agree.
* `Published3.Links.PointCategory.hoPointsMap_agreement`: so do the functors which a map of
  symmetric monoidal Segal spaces gives in the first direction.
-/

universe u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie
open BraidedDualizability BraidedDualizability.FramedPointing

noncomputable section

namespace Published3.Links.PointCategory

variable {Y Y' : NUpleSimplicialSpace.{u} 1} (h : IsSegalSpace Y.zeroSlice)
  (h' : IsSegalSpace Y'.zeroSlice)

/-- The functor that sends the class of an arrow to its path component. -/
def toPoints : hoCat Y ⥤ HoPoint h :=
  hoCat.lift (fun x => ⟨Y.objZero x⟩) (fun _ _ => Quot.lift SSet.π₀.mk fun _ _ h => h)
    (fun x => congrArg SSet.π₀.mk (Y.idHom_eq_idPoint x))
    fun _ _ _ t => HoPoint.composite_eq _ ⟨t, rfl, rfl, rfl⟩

private theorem toPoints_map_homMk {x y : Y.Obj} (a : (Y.homSpace x y).Obj) :
    (toPoints h).map (hoCat.homMk a) =
      (SSet.π₀.mk a : SSet.π₀ (mapSpace Y.zeroSlice (Y.objZero x) (Y.objZero y))) :=
  hoCat.lift_map_homMk _ _ _ _ a

private theorem toHoCat_comp_toPoints :
    FirstHoCat.toHoCat (h := h) ⋙ toPoints h = FirstHoCat.toPoints := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun a b u => heq_of_eq ?_
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective u
  exact toPoints_map_homMk h c

/-- **The homotopy category on points is equivalent to the official homotopy category.** -/
instance isEquivalence_toPoints : (toPoints h).IsEquivalence := by
  have := FirstHoCat.isEquivalence_toHoCat (h := h)
  have : (FirstHoCat.toHoCat (h := h) ⋙ toPoints h).IsEquivalence := by
    rw [toHoCat_comp_toPoints]
    exact FirstHoCat.isEquivalence_toPoints
  exact Functor.isEquivalence_of_comp_left (FirstHoCat.toHoCat (h := h)) (toPoints h)

/-- **The functors of a map of Segal spaces agree.** -/
theorem map_comp_toPoints (φ : Y ⟶ Y') :
    hoCat.map φ ⋙ toPoints h' = toPoints h ⋙ HoPoint.map ((firstRowFunctor 0).map φ) := by
  have e : FirstHoCat.toHoCat (h := h) ⋙ hoCat.map φ ⋙ toPoints h' =
      FirstHoCat.toHoCat (h := h) ⋙ toPoints h ⋙ HoPoint.map ((firstRowFunctor 0).map φ) :=
    (congrArg (· ⋙ toPoints h') (CompositionFunctor.map_comp_toHoCat φ).symm).trans
      ((congrArg (FirstHoCat.map (h := h) (h' := h') φ ⋙ ·) (toHoCat_comp_toPoints h')).trans
        ((FirstHoCat.map_comp_toPoints φ).trans
          (congrArg (· ⋙ HoPoint.map ((firstRowFunctor 0).map φ)) (toHoCat_comp_toPoints h).symm)))
  exact hoCat.functor_ext (fun x => Functor.congr_obj e ⟨x⟩) fun x y a =>
    Functor.hcongr_hom e (X := ⟨x⟩) (Y := ⟨y⟩) (SSet.π₀.mk a)

/-- The official homotopy category of a Segal space, read on points. -/
def segalToPoints {Z : SimplicialObject SSet.{u}} (hZ : IsSegalSpace Z) :
    hoCat (ofSimplicial.obj Z) ⥤ HoPoint hZ :=
  toPoints (Y := ofSimplicial.obj Z) hZ

instance {Z : SimplicialObject SSet.{u}} (hZ : IsSegalSpace Z) : (segalToPoints hZ).IsEquivalence :=
  isEquivalence_toPoints (Y := ofSimplicial.obj Z) hZ

variable {n : ℕ} {D T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}

/-- **The functors in the first direction.**  A map of symmetric monoidal Segal spaces gives in the
first direction of every value the official functor of homotopy categories. -/
theorem hoPointsMap_agreement (hD : IsSymmetricMonoidal D) (hT : IsSymmetricMonoidal T) (φ : D ⟶ T)
    (m : SegalGamma) :
    hoCat.map (ofSimplicial.map (lineMap φ m)) ⋙ segalToPoints (isSegalSpace_firstSlice hT m) =
      segalToPoints (isSegalSpace_firstSlice hD m) ⋙ ((hoPointsMap hD hT φ).app m).toFunctor :=
  map_comp_toPoints (Y := ofSimplicial.obj (line D m)) (Y' := ofSimplicial.obj (line T m))
    (isSegalSpace_firstSlice hD m) (isSegalSpace_firstSlice hT m) (ofSimplicial.map (lineMap φ m))

end Published3.Links.PointCategory
