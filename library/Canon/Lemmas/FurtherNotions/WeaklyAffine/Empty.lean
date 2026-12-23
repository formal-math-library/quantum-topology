import Canon.Lemmas.DerivedGeometry.EmptyQCohTensor
import Canon.Lemmas.DerivedGeometry.LinearSheaves.Module
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackFree
import Canon.Lemmas.FurtherNotions.WeaklyAffine.ZeroAlgebra

/-!
# The prestack without points is weakly 0-affine

Its sheaves have one object, up to equivalence.  The direct image to the point is zero, so the
functions are the zero algebra, whose modules have one object too.

## Main results

* `FurtherNotions.isVectAtGround_of_isEmpty`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack

namespace FurtherNotions

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The tensor product of modules over a semifree algebra preserves colimits in each variable. -/
theorem preservesColimits_tensorProduct_modules (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) {T}
    (hT : SymmetricMonoidalInfinityCategory.IsTensorProduct
      ⟨_, modProj (algebraVertex R), isSymmetricMonoidal_modProj R⟩ T) :
    PreservesColimitsInEachVariable.{u} T := by
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, modProj (algebraVertex R), isSymmetricMonoidal_modProj R⟩
  have := quasicategory_moduleCategory R
  exact FurtherTheory.SimplicialModules.preservesColimitsInEachVariable_of_isTensorFunctor C
    (isCocomplete_of_hasColimitsOfShape fun K hK =>
      FurtherTheory.SheafColimits.hasColimitsOfShape_moduleCategory R K hK)
    (fun i V G hG => (preservesSmallColimits_iff _).2 fun K hK =>
      ((isCompatibleWithColimitsOfShape_id_iff K C.proj).1
        (FurtherTheory.SheafColimits.isCompatibleWithColimitsOfShape_modProj R K hK)).2
          2 i V G hG) hT

/-- **The prestack without points is weakly 0-affine**: global sections are an equivalence from its
sheaves to the modules over its algebra of functions. -/
theorem isVectAtGround_of_isEmpty {E : Prestack k} (hE : ∀ d, IsEmpty (E.points.obj d)) :
    ∃ (A : (commutativeAlgebras (modProj (algebraVertex (groundSemifree k)))) _⦋0⦌)
      (D : (LinearSheaves.sheaves E).total ⟶ (LinearSheaves.sheaves (Prestack.point k)).total)
      (𝒪 : (commutativeAlgebras (LinearSheaves.sheaves E).proj) _⦋0⦌),
      IsLeftAdjoint (pullback (toPoint E)) D ∧
      (∀ e, IsCoCartesianEdge (LinearSheaves.sheaves E).proj
        ((algebraSection (LinearSheaves.sheaves E).proj 𝒪).app (op ⦋1⦌) e)) ∧
      ∃ (hΓ : InfinityCat.IsOperadMap (LinearSheaves.sheaves E).proj
          (modProj (algebraVertex (groundSemifree k)))
          (D ≫ Prestack.evaluation (Prestack.point k) (groundPoint k)))
        (hA : algebraSection (LinearSheaves.sheaves E).proj 𝒪 ≫
            D ≫ Prestack.evaluation (Prestack.point k) (groundPoint k) =
          algebraSection (modProj (algebraVertex (groundSemifree k))) A)
        (N : underlyingSSet (LinearSheaves.sheaves E) ⟶
          (underlying (commutativeModulesOver.proj (LinearSheaves.sheaves E).proj 𝒪) :
            SSet.{u + 1})),
        N ≫ moduleForget (LinearSheaves.sheaves E).proj 𝒪 =
          𝟙 (underlyingSSet (LinearSheaves.sheaves E)) ∧
        IsEquivalence (N ≫ moduleImage hΓ hA) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨z, hz⟩ := (LinearSheaves.isStableCategory_qcoh (point k)).exists_zero
  have : IsIso (LinearSheaves.sheaves E).proj := isIso_qcohProj_of_isEmpty hE
  obtain ⟨A, D, 𝒪, hD, h𝒪, hΓ, hA, N, hN, hΦ⟩ := exists_globalSections_of_isIso_proj
    (C := LinearSheaves.sheaves (point k)) (C' := LinearSheaves.sheaves E)
    (M := ⟨_, modProj (algebraVertex (groundSemifree k)), isSymmetricMonoidal_modProj _⟩)
    (fun _ => LinearSheaves.preservesColimits_tensorProduct (point k)) hz
    (fun _ => preservesColimits_tensorProduct_modules (groundSemifree k))
    (pullback_proj (toPoint E)) LinearSheaves.isSymMonFunctor_evaluation_point
    (Prestack.isVectAtGround hq.1)
  exact ⟨A, D, 𝒪, hD, h𝒪, hΓ, hA, N, hN, hΦ⟩

end FurtherNotions
