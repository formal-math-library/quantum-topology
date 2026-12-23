import Canon.LanglandsStatement.RankOne.Transform
import Canon.Lemmas.LanglandsTheory.RankOne.LeftTensored
import Canon.Lemmas.LanglandsTheory.RankOne.TensoredModule

/-!
# The infinity-category that `tensoredQCoh Y` acts on is `QCoh(Y)`

Pullback along `Y ⟶ pt` makes `tensoredQCoh Y` left tensored over `QCoh(pt)`.  The sheaf is an
equivalence from its objects over the empty family to `QCoh(Y)`, on morphisms and all higher
simplices and not only on objects.

## Main results

* `LanglandsTheory.RankOne.exists_isEquivalence_underlying_tensoredQCoh`: the equivalence.
* `LanglandsTheory.RankOne.isLeftTensored_tensoredQCoh`: `QCoh(Y)` is left tensored over `QCoh(pt)`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet

noncomputable section

namespace LanglandsTheory.RankOne

open InfinityCat DerivedGeometry DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **`tensoredQCoh Y` acts on `QCoh(Y)`**: the sheaf is an equivalence from the infinity-category
of its objects over the empty family to `QCoh(Y)`. -/
theorem exists_isEquivalence_underlying_tensoredQCoh (Y : Prestack k) :
    ∃ S : (tensoredUnderlying (associativeMonoidal (pointMonoidal k)) (tensoredQCohAlgebra Y) :
        SSet.{u + 1}) ⟶
        (QCoh Y : SSet.{u + 1}),
      S ≫ (QCoh Y).ι = (tensoredUnderlying (associativeMonoidal (pointMonoidal k)) _).ι ≫
          tensoredQCoh.sheaf Y ∧
        InfinityCat.IsEquivalence S := by
  have := quasicategory_dgAlgebra k
  have := isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y
  have hq := isDeltaMonoidal_qcohDelta Y
  obtain ⟨S, hS, hE⟩ := exists_isEquivalence_tensoredUnderlying_source
    (isDeltaMonoidal_qcohDelta (point k)) hq (isMonoidalFunctor_toPoint Y).1
  obtain ⟨_, hD, -⟩ := id hE
  have := isIso_associativeUnderlying (qcohProj Y)
  refine ⟨S ≫ associativeUnderlying (qcohProj Y), ?_,
    hE.comp (InfinityCat.isEquivalence_of_isIso _)⟩
  refine (Category.assoc _ _ _).trans ((congrArg (S ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Limits.pullback.fst _ _) hS).trans
    (Category.assoc _ _ _))

/-- The monoidal infinity-category of the point has `QCoh(pt)` as underlying infinity-category. -/
theorem exists_isEquivalence_underlying_pointMonoidal :
    ∃ S : (deltaUnderlying 1 (associativeMonoidal (pointMonoidal k)) : SSet.{u + 1}) ⟶
        (QCoh (point k) : SSet.{u + 1}),
      S ≫ (QCoh (point k)).ι = (deltaUnderlying 1 (associativeMonoidal (pointMonoidal k))).ι ≫
          Limits.pullback.fst _ _ ∧
        InfinityCat.IsEquivalence S := by
  have := quasicategory_dgAlgebra k
  have := isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) (point k)
  have := (isDeltaMonoidal_qcohDelta (point k)).isCoCartesianFibration.1
  have := quasicategory_fibre (associativeMonoidal (pointMonoidal k)) (NDelta.corolla.{u + 1} 1)
  have := isIso_associativeUnderlying (qcohProj (point k))
  exact ⟨associativeUnderlying _, Subcomplex.lift_ι _ _, InfinityCat.isEquivalence_of_isIso _⟩

/-- **`QCoh(Y)` is left tensored over `QCoh(pt)`** through pullback along `Y ⟶ pt`. -/
theorem isLeftTensored_tensoredQCoh (Y : Prestack k) :
    IsLeftTensored (pointMonoidal k) (tensoredQCohAlgebra Y) :=
  isLeftTensored_leftModuleOfFunctor (isDeltaMonoidal_qcohDelta (point k))
    (isDeltaMonoidal_qcohDelta Y) (isMonoidalFunctor_toPoint Y)

end LanglandsTheory.RankOne

end
