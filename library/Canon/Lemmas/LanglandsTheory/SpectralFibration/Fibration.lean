import Canon.LanglandsStatement.SpectralFamily
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationLeft
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.LanglandsSpectral.HK.Family.OutputFibration
import Canon.Lemmas.LanglandsTheory.SpectralFibration.PointLifts

/-!
# The spectral family is a coCartesian fibration

The spectral spaces form a left fibration over the operations of Hecke actions and the algebras and
depend only on the output, so the family of sheaves on them is a coCartesian fibration over the
category of operators: every operation has a value, pullback followed by tensor product.

## Main results

* `LanglandsTheory.SpectralFibration.isCoCartesianFibration_spectralFamily`: the family is a
  coCartesian fibration.
-/

universe u

open LanglandsSpectral
open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry LanglandsStatement

noncomputable section

namespace LanglandsTheory.SpectralFibration

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The spectral spaces form a left fibration over operations and algebras. -/
theorem leftFibrations_localSystemPoints :
    leftFibrations (lift (localSystemPoints.toOperation X W)
      (localSystemPoints.toAlgebras X W)) := by
  have hA : Quasicategory (animatedAlgebras k) := animatedAlgebras.quasicategory k
  have := InfinityCat.quasicategory_tensorObj (nerve HeckeOperation.{u})
    (animatedAlgebras k)
  have hT := (isDiscreteLeftFibration_heckeTuples (X := X)).leftFibrations
  have := SSet.leftFibrations.innerFibration hT
  have : Quasicategory (heckeTuples X).left :=
    quasicategory_of_innerFibration (heckeTuples X).hom
  have hR : leftFibrations (localSystemPoints X W).hom :=
    mappingFibration.leftFibrations_hom
      (MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) W.obj.hom
        (heckeTuples.toAlgebras X) W.property)
  have e : lift (localSystemPoints.toOperation X W) (localSystemPoints.toAlgebras X W) =
      (localSystemPoints X W).hom ≫ (heckeTuples X).hom := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, Category.assoc]; rfl
    · rw [lift_snd, Category.assoc]; rfl
  rw [e]
  exact MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hR hT

/-- So do their points over dg algebras. -/
theorem leftFibrations_dgPointsOver :
    leftFibrations (lift
      (pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k) ≫
        localSystemPoints.toOperation X W)
      (pullback.snd (localSystemPoints.toAlgebras X W) (toAnimated k))) := by
  let P := localSystemPoints.toAlgebras X W
  let Q : SSet.{u + 1} := nerve HeckeOperation.{u}
  let f := toAnimated k
  have hbot : IsPullback (Q ◁ f) (snd Q (DGAlgebra k)) (snd Q (animatedAlgebras k)) f :=
    ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift (s.fst ≫ fst Q _) s.snd)
      (fun s => by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [s.condition])
      (fun s => by simp)
      (fun s m hm hm' => by
        apply CartesianMonoidalCategory.hom_ext
        · simp [← hm]
        · simp [← hm'])⟩⟩
  refine MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp)
    (f' := pullback.fst P f) (f := Q ◁ f) ?_ (leftFibrations_localSystemPoints X W)
  refine IsPullback.of_bot ?_ ?_ hbot
  · rw [lift_snd, lift_snd]
    exact IsPullback.of_hasPullback P f
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, lift_fst, whiskerLeft_fst, lift_fst]
    · rw [Category.assoc, Category.assoc, whiskerLeft_snd, lift_snd, lift_snd_assoc]
      exact pullback.condition

/-- The spectral spaces depend only on the output. -/
theorem liftsAlongOutputs_localSystemPoints :
    LiftsAlongOutputs
      (pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k) ≫
        localSystemPoints.toOperation X W)
      (pullback.snd (localSystemPoints.toAlgebras X W) (toAnimated k)) := by
  intro C θ hθ A w hw hA
  obtain ⟨l, hl₁, hlA, hlω, hlβ⟩ := exists_localSystemPoints_lift W θ
    (fun c => KeepsOutput.keepsTuples (hθ c)) A
    (w ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans hw)
    (hA.trans (by simp only [Category.assoc]))
  refine ⟨pullback.lift l (fst _ _ ≫ w ≫ pullback.snd _ _)
    (by rw [hlβ]; simp only [Category.assoc, pullback.condition]), ?_, ?_, ?_, ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hl₁]
    · rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc]
  · refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst, hlA]
    · simp only [Category.assoc, pullback.lift_snd, whiskerRight_fst_assoc]
  · rw [pullback.lift_fst_assoc, hlω]
  · rw [pullback.lift_snd]

/-- **The sheaves on spectral spaces form a coCartesian fibration** over the category of operators
of Hecke actions. -/
theorem isCoCartesianFibration_spectralFamily [Algebra ℚ k] :
    IsCoCartesianFibration (spectralFamily.proj X W) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  exact isCoCartesianFibration_proj_of_liftsAlongOutputs (leftFibrations_dgPointsOver X W)
    (liftsAlongOutputs_localSystemPoints X W) hm.1
    (hasPartitionExtensions_of_isCoCartesianFamily hm)

end LanglandsTheory.SpectralFibration
