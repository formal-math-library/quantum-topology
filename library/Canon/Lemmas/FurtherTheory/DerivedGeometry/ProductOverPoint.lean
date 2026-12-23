import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductMaps

/-!
# Fibre products of prestacks over the point

Every prestack has one map to the point, and paths in the point are constant.  So maps into a fibre
product over the point are pairs of maps, and the second projection followed by the inclusion of
constant paths is the map to the path replacement.

## Main results

* `FurtherTheory.fibreProduct_hom_ext_point`
* `FurtherTheory.fibreProduct_snd_incl`
-/

universe u

open CategoryTheory Limits SSet MonoidalCategory Simplicial
open DerivedGeometry DerivedGeometry.Prestack

namespace FurtherTheory

variable {k : Type u} [CommRing k] {T X U : Prestack k}

/-- A prestack has one map to the point. -/
theorem hom_ext_point (a b : X ⟶ point k) : a = b :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((Category.comp_id _).symm.trans
    ((Over.w a.hom).trans ((Over.w b.hom).symm.trans (Category.comp_id _)))))

variable {f : X ⟶ point k} {g : U ⟶ point k}

/-- Maps into a fibre product over the point agree when their projections do. -/
theorem fibreProduct_hom_ext_point {a b : T ⟶ fibreProduct f g}
    (h₁ : a ≫ fibreProduct.fst f g = b ≫ fibreProduct.fst f g)
    (h₂ : a ≫ fibreProduct.snd f g = b ≫ fibreProduct.snd f g) : a = b := by
  have hs (c : T ⟶ fibreProduct f g) :
      (c.hom.left ≫ fibreProduct.path f g) ≫ VerticalPath.proj (point k).obj.hom = T.obj.hom := by
    rw [← VerticalPath.source_comp, ← VerticalPath.ends_fst_assoc, Category.assoc]
    erw [← pullback.condition_assoc, pullback.lift_fst_assoc]
    exact (congrArg (c.hom.left ≫ ·) (Category.assoc _ _ _)).trans
      ((congrArg (fun t => c.hom.left ≫ pullback.fst _ _ ≫ t)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w f.hom)))).trans (Over.w c.hom))
  refine fibreProduct.hom_ext h₁ h₂ (VerticalPath.hom_ext _ ?_)
  have he (c : T ⟶ fibreProduct f g) :
      (c.hom.left ≫ fibreProduct.path f g) ▷ Δ[1] ≫ VerticalPath.ev (point k).obj.hom =
        CartesianMonoidalCategory.fst _ _ ≫ T.obj.hom := by
    refine (Category.comp_id _).symm.trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ ·) (VerticalPath.ev_comp (point k).obj.hom)).trans ?_
    rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, hs]
  exact (he a).trans (he b).symm

variable (f g)

/-- Over the point the second projection, followed by the inclusion of constant paths, is the map to
the path replacement. -/
theorem fibreProduct_snd_incl :
    fibreProduct.snd f g ≫ pathReplacement.incl g = fibreProduct.toPathReplacement f g :=
  fibreProduct_hom_ext_point (hom_ext_point _ _) (by
    rw [fibreProduct.toPathReplacement_snd, Category.assoc]
    exact (congrArg (fibreProduct.snd f g ≫ ·) (fibreProduct.lift_snd _ _
      ((Category.comp_id g).trans (Category.id_comp g).symm))).trans (Category.comp_id _))

end FurtherTheory
