import Canon.LanglandsStatement.LocalSystemFamily
import Canon.Lemmas.LanglandsTheory.Sections.FibrewiseIsofibration
import Canon.Lemmas.LanglandsTheory.SpectralFibration.Fibration
import Canon.Lemmas.LanglandsTheory.Tori.ScalarFamily

/-!
# Keeping the scalars of the spectral family is an isofibration over the operators

Together with the projection to the operators of Hecke actions, keeping the scalar colours is an
inner fibration that is fibred in isofibrations.  As the spectral family lifts invertible edges of
the operators, it is then an isofibration onto the scalar families over the operators.

See more: Lurie, *Higher Topos Theory*, 2.4.6.5; Gaitsgory–Raskin, *Proof of the geometric
Langlands conjecture I*, 1.4.

## Main results

* `LanglandsTheory.innerFibration_keepScalars`: the inner fibration.
* `LanglandsTheory.isIsofibration_keepScalars`: the isofibration.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

omit [CharZero k] in
/-- The kept scalar points are among those of the spectral spaces. -/
theorem mono_scalarColourPoints : Mono (spectralFamily.scalarColourPoints X W) :=
  mono_of_scalarPoints _ (spectralFamily.scalarColourPoints_toOperation X W)
    (pullback.lift_snd _ _ _)

/-- **Keeping scalars is an inner fibration** onto the scalar families over the operators. -/
theorem innerFibration_keepScalars :
    InnerFibration (pullback.lift (spectralFamily.keepScalars X W) (spectralFamily.proj X W)
      (spectralFamily.keepScalars_proj X W)) :=
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have := mono_scalarColourPoints X W
  innerFibration_keep scalarEmbedding (moduleFamilyProj k)
    (spectralFamily.scalarColourPoints X W) (spectralFamily.scalarColourPoints_toOperation X W)
    (pullback.lift_snd _ _ _) (isCoCartesianFibration_moduleFamilyProj k)
    (fun _ _ h₀ hn _ => extendsFromParts_horn _ _
      (SpectralFibration.leftFibrations_dgPointsOver X W)
      (isCoCartesianFibration_moduleFamilyProj k) (hasPartitionExtensions_moduleFamilyProj k)
      h₀ hn)
    (fun _ _ h₀ hn _ => extendsFromParts_horn _ _ leftFibrations_scalarPairs
      (isCoCartesianFibration_moduleFamilyProj k) (hasPartitionExtensions_moduleFamilyProj k)
      h₀ hn)

/-- **Keeping scalars is an isofibration** onto the scalar families over the operators. -/
theorem isIsofibration_keepScalars :
    InfinityCat.IsIsofibration
      (pullback.lift (spectralFamily.keepScalars X W) (spectralFamily.proj X W)
        (spectralFamily.keepScalars_proj X W)) := by
  have := quasicategory_moduleBase k
  have := mono_scalarColourPoints X W
  have : InnerFibration (pullback.lift
      (correspondenceFamily.keep scalarEmbedding (moduleFamilyProj k)
        (spectralFamily.scalarColourPoints X W) (spectralFamily.scalarColourPoints_toOperation X W)
        (pullback.lift_snd _ _ _))
      (correspondenceFamily.proj _ _ _) (correspondenceFamily.keep_proj _ _ _ _ _)) :=
    innerFibration_keepScalars X W
  have hq := SpectralFibration.isCoCartesianFibration_spectralFamily X W
  have : InnerFibration (correspondenceFamily.proj
      (pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k) ≫
        localSystemPoints.toOperation X W)
      (pullback.snd (localSystemPoints.toAlgebras X W) (toAnimated k)) (moduleFamilyProj k)) := hq.1
  have := innerFibration_scalarFamily_proj k
  have : InnerFibration (pullback.snd (scalarFamily.proj k)
      (nerveMap scalarPart.{u + 1})) :=
    ⟨MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) InnerFibration.mem⟩
  have := innerFibration_keepScalars X W
  exact Sections.isIsofibration_of_fibrewise _ (pullback.lift_snd _ _ _) hq fun s =>
      isIsofibration_fibreMap_keep scalarEmbedding (moduleFamilyProj k)
        (spectralFamily.scalarColourPoints X W) (spectralFamily.scalarColourPoints_toOperation X W)
        (pullback.lift_snd _ _ _) (isCoCartesianFibration_moduleFamilyProj k) s

end LanglandsTheory

end
