/-
Base change of right anodyne maps and smooth maps of simplicial sets.
-/
import Canon.Bridge.Proofs.Export.Higher.RightAnodyne
import Canon.Lemmas.Links2.Proofs.Quasicategory.ProperMorphism
import Canon.Published2.InfinityCat.SmoothMap

/-!
# Smooth maps and base change of right anodyne maps

The proofs ask of a map of simplicial sets that base change along it carries right anodyne maps to
right anodyne maps.  Officially such a map is called smooth.  The proofs construct the base change
as a subcomplex of a product, and officially it is a pullback; the two properties are the same.

## Main result

* `Published2.Links.Quasicategory.preservesRightAnodyne_iff_smoothSimplicialMaps`
-/

universe u

open CategoryTheory Limits
open SSet.baseChange (PreservesRightAnodyne)

namespace Published2.Links.Quasicategory

variable {W T : SSet.{u}} {ω : W ⟶ T}

/-- Base change along a map of simplicial sets preserves right anodyne maps exactly when the map is
smooth. -/
theorem preservesRightAnodyne_iff_smoothSimplicialMaps :
    PreservesRightAnodyne ω ↔ smoothSimplicialMaps ω := by
  have hf {A B : Over T} (i : A ⟶ B) : ((Over.pullback ω).map i).left ≫ pullback.fst B.hom ω =
      pullback.fst A.hom ω ≫ i.left := pullback.lift_fst _ _ _
  have hs {A B : Over T} (i : A ⟶ B) : ((Over.pullback ω).map i).left ≫ pullback.snd B.hom ω =
      pullback.snd A.hom ω := pullback.lift_snd _ _ _
  constructor
  · intro h A B i hi
    have s := (IsPullback.of_hasPullback B.hom ω).flip
    have t : IsPullback ((Over.pullback ω).map i).left (pullback.fst A.hom ω)
        (pullback.fst B.hom ω) i.left :=
      IsPullback.of_right (by
        rw [hs i, Over.w i]
        exact (IsPullback.of_hasPullback A.hom ω).flip) (hf i) s
    exact (Export.rightAnodyne_iff_o _).2
      (rightAnodyne_of_isPullback h s t ((Export.rightAnodyne_iff_o _).1 hi))
  · rintro h A B i _ π rfl hi
    have s := SSet.baseChange.isPullback ω π
    have s' := (IsPullback.of_hasPullback π ω).flip
    have r := SSet.baseChange.isPullback ω (i ≫ π)
    have r' := (IsPullback.of_hasPullback (i ≫ π) ω).flip
    let f : Over.mk (i ≫ π) ⟶ Over.mk π := Over.homMk i rfl
    have := (Export.rightAnodyne_iff_o _).1 (h f ((Export.rightAnodyne_iff_o _).2 hi))
    have e : (r.isoIsPullback _ _ r').hom ≫ ((Over.pullback ω).map f).left =
        SSet.baseChange.map ω i rfl ≫ (s.isoIsPullback _ _ s').hom := by
      refine s'.hom_ext ?_ ?_
      · exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (hs f)).trans <|
          (r.isoIsPullback_hom_fst _ _ r').trans <| .symm <| (Category.assoc _ _ _).trans <|
          congrArg (_ ≫ ·) (s.isoIsPullback_hom_fst _ _ s')
      · exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (hf f)).trans <|
          (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ i) (r.isoIsPullback_hom_snd _ _ r')).trans <| .symm <|
          (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) (s.isoIsPullback_hom_snd _ _ s')
    exact (MorphismProperty.arrow_mk_iso_iff SSet.rightFibrations_o.llp
      (Arrow.isoMk (r.isoIsPullback _ _ r') (s.isoIsPullback _ _ s') e)).2 this

end Published2.Links.Quasicategory
