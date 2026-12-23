import Canon.Lemmas.InfinityCat.LeftModuleFamily.StepTrivialFibration
import Canon.Lemmas.InfinityCat.RestrictionInvertibleLift
import Canon.Lemmas.InfinityTwo.HomValue
import Canon.Lemmas.InfinityTwo.ShapesOfValues

/-!
# The maps from the simplices to a quasicategory

The maps from the simplices to a quasicategory `C` form a simplicial object in simplicial sets. The
maps from a simplicial set `K` to it are the maps from `K` to `C`. So it is fibrant in both
directions.

## Main results

* `AdditionalLemmas.InfinityTwo.isIso_toShapeSpace_mapsTo`
* `AdditionalLemmas.InfinityTwo.isBifibrant_mapsTo`
-/

universe u

open CategoryTheory SSet Simplicial Opposite HigherFusion FoundationalLemmas.Joyal MonoidalCategory

namespace AdditionalLemmas.InfinityTwo

variable {C K : SSet.{u}} {q d : SimplexCategoryᵒᵖ}

/-- The simplicial set of maps to `C`, as a functor of the source. -/
abbrev mapsTo (C : SSet.{u}) : SSet.{u}ᵒᵖ ⥤ SSet.{u} :=
  MonoidalClosed.internalHom.flip.obj C

/-- The identity of a simplex. -/
abbrev topSimplex (d : SimplexCategoryᵒᵖ) : (stdSimplex.obj d.unop : SSet.{u}).obj d :=
  stdSimplex.objEquiv.symm (𝟙 d.unop)

/-- The map that names a simplex sends the identity to the simplex. -/
theorem yonedaEquiv_symm_topSimplex (x : K.obj d) :
    (SSet.yonedaEquiv.symm x).app d (topSimplex d) = x :=
  SSet.yonedaEquiv.apply_symm_apply x

/-- The values of the family glued from maps out of the simplices. -/
noncomputable def gluedMap (s : (shapeSpace K (stdSimplex.op ⋙ mapsTo C)).obj q) (f : q ⟶ d)
    (x : K.obj d) : C.obj d :=
  homValue (K := stdSimplex.obj d.unop) (shapeSpace.value s x) f (topSimplex d)

/-- The glued values at the faces of a simplex `y` are those of the map at `y`. -/
theorem gluedMap_map (s : (shapeSpace K (stdSimplex.op ⋙ mapsTo C)).obj q) (f : q ⟶ d)
    {b : SimplexCategoryᵒᵖ} (y : K.obj b) (z : (stdSimplex.obj b.unop : SSet.{u}).obj d) :
    gluedMap s f ((SSet.yonedaEquiv.symm y).app d z) =
      homValue (K := stdSimplex.obj b.unop) (shapeSpace.value s y) f z := by
  let ρ : d.unop ⟶ b.unop := stdSimplex.objEquiv z
  have nat : shapeSpace.value s (K.map ρ.op y) =
      ((mapsTo C).map (SSet.stdSimplex.map ρ).op).app q (shapeSpace.value s y) :=
    NatTrans.naturality_apply (s : K ⟶ (stdSimplex.op ⋙ mapsTo C).flip.obj q) ρ.op y
  refine (congrArg (fun t => homValue (K := stdSimplex.obj d.unop) t f (topSimplex d)) nat).trans ?_
  refine (homValue_pre _ _ _ _).trans ?_
  exact congrArg (homValue (K := stdSimplex.obj b.unop) (shapeSpace.value s y) f)
    (stdSimplex.objEquiv.injective (Category.id_comp ρ))

/-- The glued values are natural. -/
theorem gluedMap_naturality (s : (shapeSpace K (stdSimplex.op ⋙ mapsTo C)).obj q)
    {d' : SimplexCategoryᵒᵖ} (ψ : d ⟶ d') (f : q ⟶ d) (x : K.obj d) :
    gluedMap s (f ≫ ψ) (K.map ψ x) = C.map ψ (gluedMap s f x) := by
  have h : K.map ψ x = (SSet.yonedaEquiv.symm x).app d'
      ((stdSimplex.obj d.unop : SSet.{u}).map ψ (topSimplex d)) :=
    (congrArg (K.map ψ) (yonedaEquiv_symm_topSimplex x).symm).trans
      (NatTrans.naturality_apply (SSet.yonedaEquiv.symm x) ψ (topSimplex d)).symm
  refine (congrArg (gluedMap s (f ≫ ψ)) h).trans ((gluedMap_map s (f ≫ ψ) x _).trans ?_)
  exact homValue_naturality (K := stdSimplex.obj d.unop) (shapeSpace.value s x) ψ f (topSimplex d)

/-- The maps from `K` to the simplicial object of the maps from the simplices to `C` are the maps
from `K` to `C`. -/
instance isIso_toShapeSpace_mapsTo (K : SSet.{u}) : IsIso (toShapeSpace (mapsTo C) K) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun q => (isIso_iff_bijective _).2 ⟨fun s t h => ?_,
    fun s => ?_⟩
  · refine homValue_ext fun d f x => ?_
    have e (r : ((ihom K).obj C).obj q) : homValue r f x = homValue (K := stdSimplex.obj d.unop)
        (shapeSpace.value ((toShapeSpace (mapsTo C) K).app q r) x) f (topSimplex d) :=
      (congrArg (homValue r f) (yonedaEquiv_symm_topSimplex x).symm).trans
        (homValue_pre _ _ _ _).symm
    rw [e s, e t, h]
  · let t : ((ihom K).obj C).obj q := (
      { app := fun d f => ↾fun x => gluedMap s f x
        naturality := fun {_ _} ψ f => by
          ext x
          exact gluedMap_naturality s ψ f x } : K.HomObj C (coyoneda.obj (op q)))
    refine ⟨t, shapeSpace.hom_ext fun a x => homValue_ext fun d f c => ?_⟩
    exact (homValue_pre _ _ _ _).trans (gluedMap_map s f x c)

/-- The simplicial object of the maps from the simplices to a quasicategory is fibrant in both
directions. -/
theorem isBifibrant_mapsTo [Quasicategory C] : IsBifibrant (stdSimplex.op ⋙ mapsTo C) where
  toIsReedyFibrant := isReedyFibrant_of_isIsofibration fun g _ => InfinityCat.isIsofibration_pre g
  rlp g _ hg := (MorphismProperty.arrow_mk_iso_iff _ (resValueIso (mapsTo C) g)).1
    (InfinityCat.rlp_monomorphisms_of_isIsofibration (InfinityCat.isIsofibration_pre g)
      (hg.isEquivalence_pre C))

end AdditionalLemmas.InfinityTwo
