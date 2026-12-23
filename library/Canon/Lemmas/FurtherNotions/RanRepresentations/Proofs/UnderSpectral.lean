import Canon.Lemmas.FurtherNotions.RanRepresentations.TargetPoints
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.ColourReadings

/-!
# Points over operations with a map to their target, as spectral points

Let a category have a functor to the factorisation operad.  The points of representations over the
images of its operations with a map from an object to their target are spectral points, beside the
module without labels, naturally in the object.

## Main definitions and results

* `FurtherNotions.underSpectral`: the spectral points, with `FurtherNotions.underSpectral_operations` and
  `FurtherNotions.precomp_underSpectral`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits CartesianMonoidalCategory DerivedGeometry
  LanglandsStatement SatakeTheory

noncomputable section

namespace FurtherNotions

variable {D : Type (u + 1)} [Category.{0} D] (g : D ⥤ FactorisationOperad.{u + 1}) (d : D)

/-- The operations with a map to their target, beside the module without labels. -/
abbrev besideUnder :
    OperationUnder (g ⋙ FactorisationOperad.toFinPtd) d ⥤ HeckeOperation.{u} :=
  OperationUnder.forget _ d ⋙ ColourMarks.besideAlong g

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The points over them, as spectral points. -/
abbrev underSpectral : underPoints g (colourOperations X W) d ⟶
    pullback (localSystemPoints.toAlgebras X W) (toAnimated k) :=
  underPoints.toImage _ d ≫ ColourMarks.imageSpectral g X W

/-- Their operations. -/
theorem underSpectral_operations : pullback.fst _ _ ≫ nerveMap (besideUnder g d) =
    (underSpectral g d X W ≫ dgPointTuples X W) ≫ (heckeTuples X).hom ≫ fst _ _ := by
  have h : pullback.fst _ _ ≫ nerveMap (OperationUnder.forget _ d) =
      underPoints.toImage (g := g) (colourOperations X W) d ≫ pullback.fst _ _ :=
    (pullback.lift_fst _ _ _).symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (ColourMarks.besideAlong g))
    h).trans ((Category.assoc _ _ _).trans ((congrArg (underPoints.toImage _ d ≫ ·)
      (ColourMarks.imageSpectral_operations X W)).trans ?_)))
  simp only [Category.assoc]

variable {g d} {d' : D}

/-- They are natural. -/
theorem precomp_underSpectral (f : d ⟶ d') :
    underPoints.precomp (colourOperations X W) f ≫ underSpectral g d X W =
      underSpectral g d' X W := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ColourMarks.imageSpectral g X W) ?_)
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (underPoints.precomp _ f ≫ ·)
      (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _).symm)))
  · exact (Category.assoc _ _ _).trans ((congrArg (underPoints.precomp _ f ≫ ·)
      (pullback.lift_snd _ _ _)).trans ((pullback.lift_snd _ _ _).trans
        (pullback.lift_snd _ _ _).symm))

end FurtherNotions

end
