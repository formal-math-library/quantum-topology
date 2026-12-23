import Canon.DerivedGeometry.DGCategory
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.DGModule.Restriction
import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CommutativeModules.LiftInner
import Canon.Lemmas.InfinityCat.CompactlyGeneratedDualisable
import Canon.Lemmas.InfinityCat.RightAdjointLimits
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.FurtherNotions.PerfectStacks.ModulesGenerated
import Canon.Lemmas.FurtherNotions.SelfModule.FunctorModule
import Canon.Lemmas.FurtherNotions.SelfModule.Presentable
import Canon.Lemmas.FurtherNotions.SelfModule.PresentableRestriction

/-!
# Modules over algebras are DG categories

Over an algebra over the rational numbers, complexes act on themselves by the tensor product, and
base change lets them act on the modules over every semifree algebra.  The tensor product and base
change preserve small colimits, so both are DG categories.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.1.10.

## Main results

* `FurtherNotions.PerfectModules.isDGCategory_selfModule`
* `FurtherNotions.PerfectModules.exists_isDGCategoryByBaseChange`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry

namespace FurtherNotions.PerfectModules

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The modules over a semifree algebra are presentably symmetric monoidal. -/
theorem isPresentablySymmetricMonoidal_modTensorCategory
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (modTensorCategory R).IsPresentablySymmetricMonoidal.{u} := by
  have : Quasicategory (underlying (modTensorCategory R).proj : SSet.{u + 1}) :=
    (isStableCategory_moduleCategory R).quasicategory
  have hp := (compactlyGenerated_modTensorCategory R).1.isPresentable
  refine ⟨⟨inferInstance, hp⟩, fun T hT =>
    FurtherTheory.SimplicialModules.preservesColimitsInEachVariable_of_isTensorFunctor
      (modTensorCategory R) hp.1 (fun i V G hG => (preservesSmallColimits_iff _).2 fun K hK =>
        ((isCompatibleWithColimitsOfShape_id_iff K _).1
          (FurtherTheory.SheafColimits.isCompatibleWithColimitsOfShape_modProj R K hK)).2
            2 i V G hG) hT⟩

/-- **Complexes are a DG category**, on which they act by their tensor product. -/
theorem isDGCategory_selfModule :
    IsDGCategory k (selfModule.toBase (vectProj k)) (selfModule.toAlgebra (vectProj k)) := by
  refine ⟨(isPresentableCommutativeModule_selfModule_iff _).2
    (isPresentablySymmetricMonoidal_modTensorCategory (groundSemifree k)), ?_⟩
  obtain ⟨S, ⟨i₁, _, S', h₁, h₂⟩, -⟩ := exists_isEquivalence_sources
    (modTensorCategory (groundSemifree k)).isSymmetricMonoidal.isCoCartesianFibration 0
  exact isStableCategory_of_isEquivalence ⟨inferInstance, i₁, _, h₂.symm, h₁.symm⟩
    (isStableCategory_moduleCategory (groundSemifree k))

/-- **The modules over every algebra are a DG category by base change** from the ground ring. -/
theorem exists_isDGCategoryByBaseChange (v : (DGAlgebra k) _⦋0⦌) :
    ∃ C, IsDGCategoryByBaseChange v C := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  obtain ⟨F, F₁, G, hF, hFm, hF₁, -, hg, hS, ⟨adj⟩⟩ :=
    exists_transport_restriction (R := groundSemifree k) (S := R) (fromGround R.1)
  have h : IsDGCategory k (functorModule.toBase (modProj (algebraVertex R)) F)
      (functorModule.toAlgebra (modProj (algebraVertex R)) F) := by
    refine ⟨isPresentableCommutativeModule_restrictAlong
      ((isPresentableCommutativeModule_selfModule_iff _).2
        (isPresentablySymmetricMonoidal_modTensorCategory R))
      (isSymmetricMonoidal_modProj (groundSemifree k)) hFm ?_, ?_⟩
    · have e : fibreMap F hFm.1 (NFin.pt 1) = F₁ :=
        (cancel_mono (underlying (modProj (algebraVertex R))).ι).1
          ((Subcomplex.lift_ι _ _).trans hF₁.symm)
      rw [e]
      exact fun _ _ _ _ hc => adj.mapsToColimit hc
    · obtain ⟨i₁, _, S', h₁, h₂⟩ := isEquivalence_functorModuleFamily_zero
        (isSymmetricMonoidal_modProj (groundSemifree k)) (isSymmetricMonoidal_modProj R) hFm
      exact isStableCategory_of_isEquivalence ⟨inferInstance, i₁, _, h₂.symm, h₁.symm⟩
        (isStableCategory_moduleCategory R)
  have := h.1.choose.innerFibration_lift
  exact ⟨Over.mk (lift (functorModule.toBase _ F) (functorModule.toAlgebra _ F)),
    by simpa using h, algebraEdge (R := groundSemifree k) (S := R) (fromGround R.1), F, 𝟙 _, hF,
    hFm, CatTransfer.isEquivalenceOver_refl (lift (functorModule.toBase _ F)
      (functorModule.toAlgebra _ F))⟩

end FurtherNotions.PerfectModules
