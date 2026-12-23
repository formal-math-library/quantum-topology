import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.DiscreteSpacesEquivalence
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.MappingSpaceInvertible

/-!
# A right adjoint on the maps out of a value of a fully faithful left adjoint

If the left adjoint of an adjunction of quasicategories is fully faithful on homotopy
categories, the right adjoint induces homotopy equivalences on the mapping spaces out of values
of the left adjoint.

## Main results

* `LanglandsSpectral.isHomotopyEquivalence_mapSpaceMap_rightAdjoint`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- The map of a constant map, as a vertex, is the constant map. -/
theorem homOfVertex_mapVertex_const {K X : SSet.{u}} (a : X _⦋0⦌) :
    SSet.homOfVertex (MapEdge.mapVertex (SSet.const a : K ⟶ X) : ((ihom K).obj X) _⦋0⦌) =
      SSet.const a := by
  unfold SSet.homOfVertex
  rw [show (MapEdge.mapVertex (SSet.const a : K ⟶ X) : ((ihom K).obj X) _⦋0⦌) =
    TwoCells.funSimplex (fst K Δ[0] ≫ SSet.const a) from rfl,
    uncurry_yonedaEquiv_symm_funSimplex, lift_fst_assoc, Category.id_comp]

/-- **A right adjoint is an equivalence on the maps out of a value of a fully faithful left
adjoint.** -/
theorem isHomotopyEquivalence_mapSpaceMap_rightAdjoint [Quasicategory C.obj] [Quasicategory D.obj]
    (adj : InfinityCat.Adjunction F G) (hfull : (HoCat.functor F).Full)
    (hfaith : (HoCat.functor F).Faithful) (a : C.obj _⦋0⦌) (y : D.obj _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap G.hom (F.hom.app _ a) y) := by
  refine MappingClass.isHomotopyEquivalence_mapSpaceMap_of_bijective _ fun M => ?_
  have : Quasicategory (InfinityCat.funQCat M C).obj := (InfinityCat.funQCat M C).property
  have : Quasicategory (InfinityCat.funQCat M D).obj := (InfinityCat.funQCat M D).property
  -- the unit at a constant map is invertible
  let A := (adj.funQCat M).homotopyCategoryAdjunction
  let v : (InfinityCat.funQCat M C).obj _⦋0⦌ := MapEdge.mapVertex (SSet.const a)
  have hu : IsIso (adj.homotopyCategoryAdjunction.unit.app (HomotopyCategory.mk a)) := inferInstance
  have hv : IsIso (A.unit.app (HomotopyCategory.mk v)) := by
    refine (SSet.isInvertibleEdge_iff_isIso_homMk _).1
      (isInvertibleEdge_postcompTransformation adj.unit v fun m => ?_)
    have hm : (SSet.homOfVertex v).app _ m = a :=
      (congrArg (fun φ => φ.app _ m) (homOfVertex_mapVertex_const (K := M) a)).trans
        (SSet.const_app_vertex _ _)
    rw [hm]
    exact (SSet.isInvertibleEdge_iff_isIso_homMk _).2 hu
  have hF : (HoCat.functor (funQCatMap M F)).obj (HomotopyCategory.mk v) =
      HomotopyCategory.mk (V := (truncation 2).obj (InfinityCat.funQCat M D).obj)
        (MapEdge.mapVertex (SSet.const (F.hom.app _ a))) :=
    MappingClass.obj_mk_const F.hom a
  let Y : ((truncation 2).obj (InfinityCat.funQCat M D).obj).HomotopyCategory :=
    HomotopyCategory.mk (MapEdge.mapVertex (SSet.const y))
  have key : Function.Bijective fun m : (HoCat.functor (funQCatMap M F)).obj
      (HomotopyCategory.mk v) ⟶ Y => (HoCat.functor (funQCatMap M G)).map m := by
    have h := (A.homEquiv (HomotopyCategory.mk v) Y).bijective
    have e : ⇑(A.homEquiv (HomotopyCategory.mk v) Y) =
        (fun n => A.unit.app _ ≫ n) ∘ fun m => (HoCat.functor (funQCatMap M G)).map m :=
      funext fun m => A.homEquiv_unit _ _ m
    rw [e] at h
    have hp : Function.Bijective fun n : (HoCat.functor (funQCatMap M G)).obj
        ((HoCat.functor (funQCatMap M F)).obj (HomotopyCategory.mk v)) ⟶
          (HoCat.functor (funQCatMap M G)).obj Y => A.unit.app _ ≫ n :=
      (asIso (A.unit.app (HomotopyCategory.mk v))).homFromEquiv.symm.bijective
    exact (Function.Bijective.of_comp_iff' hp _).1 h
  rw [hF] at key
  exact key

end LanglandsSpectral

end
