import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.Dualisable
import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionLeftMate
import Canon.Lemmas.InfinityCat.DualWords.LeftTriangle
import Canon.Lemmas.InfinityCat.LinearAdjoint.MateComparison
import Canon.Lemmas.InfinityCat.Operators.DualSymm
import Canon.Lemmas.InfinityCat.Operators.Homotopy
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex

/-!
# Mates at dualisable objects are invertible

In the monoidal infinity-category that underlies a symmetric monoidal one a dualisable object acts
on the homotopy category of every tensored infinity-category by a functor with adjoints on both
sides, given by a dual, compatibly with linear functors.  So for an adjoint of a linear functor
the mates at a dualisable object are invertible (Gaitsgory–Rozenblyum, Chapter 1,
Lemma 9.3.6, for a dualisable object).

## Main results

* `InfinityCat.IsLinearFunctor.isIso_rightMate_of_isDualisable`.
* `InfinityCat.IsLinearFunctor.isIso_leftMate_of_isDualisable`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open CategoryTheory.SegalAction
open InfinityCat.HomotopyAction

namespace InfinityCat

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- The functor of homotopy categories of the projection of the underlying monoidal
infinity-category. -/
noncomputable abbrev associativeToTotalHo :=
  mapHomotopyCategory ((truncation 2).map
    (Limits.pullback.fst C.proj (nerveMap (DeltaN.cut.{u} 1))))

/-- A dualisable object and a dual of it give a pair of words over the underlying monoidal
infinity-category. -/
theorem exists_isDualPair_of_isDualisable
    [Quasicategory (associativeMonoidalTotal C.proj)]
    (a : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) _⦋0⦌)
    (ha : IsDualisable C.proj ((associativeUnderlying C.proj).app _ a)) :
    IsPullbackFunctor (associativeToTotalHo C) (baseFunctor (associativeMonoidal C.proj))
        (DeltaN.cut.{u} 1) (homotopyIndex C.proj) ∧
      ∃ b, (baseFunctor (associativeMonoidal C.proj)).obj b = ordinal 1 ∧
        IsDualPair (homotopyIndex C.proj)
          ((associativeToTotalHo C).obj (HomotopyCategory.mk a.1))
          ((associativeToTotalHo C).obj b) := by
  have hΦ : IsPullbackFunctor (associativeToTotalHo C)
      (baseFunctor (associativeMonoidal C.proj)) (DeltaN.cut.{u} 1) (homotopyIndex C.proj) := by
    have : Quasicategory (Limits.pullback (Operators.projNerve C)
        (nerveMap (DeltaN.cut.{u} 1))) := ‹Quasicategory (associativeMonoidalTotal C.proj)›
    exact isPullbackFunctor_homotopy (D := (DeltaN.{u} 1)ᵒᵖ) (Operators.projNerve C)
      (DeltaN.cut.{u} 1)
  obtain ⟨y, hy⟩ := ha
  obtain ⟨b, hb, hby⟩ := hΦ.exists_obj (ordinal 1) (HomotopyCategory.mk y.1) hy.2.1
  exact ⟨hΦ, b, hb, hby ▸ hy⟩

variable {C} {M N : SSet.{u}} {r : M ⟶ associativeMonoidalTotal C.proj}
  {r' : N ⟶ associativeMonoidalTotal C.proj} {F : M ⟶ N}
  (hF : IsLinearFunctor (associativeMonoidal C.proj) r r' F)
  (hM : IsLeftTensored (associativeMonoidal C.proj) r)
  (hN : IsLeftTensored (associativeMonoidal C.proj) r')
include hM hN

/-- The mate along a right adjoint of the compatibility of a linear functor with the action of a
dualisable object is invertible. -/
theorem IsLinearFunctor.isIso_rightMate_of_isDualisable
    {a : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) _⦋0⦌}
    (ha : IsDualisable C.proj ((associativeUnderlying C.proj).app _ a))
    {G₀ : (toBaseHo r' ⋙ baseFunctor (associativeMonoidal C.proj)).Fiber (ordinal 0) ⥤
      (toBaseHo r ⋙ baseFunctor (associativeMonoidal C.proj)).Fiber (ordinal 0)}
    (adj₀ : (hF.homotopyLinearHom hM hN).fibreFunctor ⊣ G₀) (k) :
    IsIso (adj₀.homEquiv
      ((act hM.isTensored_homotopy (objectWord _ a)).obj (G₀.obj k))
      ((act hN.isTensored_homotopy (objectWord _ a)).obj k)
      (((hF.homotopyLinearHom hM hN).compIso hM.isTensored_homotopy
          hN.isTensored_homotopy (objectWord _ a)).hom.app (G₀.obj k) ≫
        (act hN.isTensored_homotopy (objectWord _ a)).map (adj₀.counit.app k))) := by
  have := hM.isDeltaMonoidal.isCoCartesianFibration.quasicategory_nDelta
  obtain ⟨hΦ, b, hb, hab⟩ := exists_isDualPair_of_isDualisable C a ha
  obtain ⟨D, hD⟩ := DualWords.exists_adjunctions hΦ
    (Operators.isOperatorCategory_homotopyIndex C) (baseFunctor_obj_deltaUnderlying a) hb hab
  obtain ⟨adjM, hadjM⟩ := hD hM.isTensored_homotopy
  obtain ⟨adjN, hadjN⟩ := hD hN.isTensored_homotopy
  exact D.isIso_mate hM.isTensored_homotopy hN.isTensored_homotopy
    (hF.homotopyLinearHom hM hN) adj₀ adjM hadjM adjN hadjN k

/-- The mate along a left adjoint of the compatibility of a linear functor with the action of a
dualisable object is invertible. -/
theorem IsLinearFunctor.isIso_leftMate_of_isDualisable
    {a : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) _⦋0⦌}
    (ha : IsDualisable C.proj ((associativeUnderlying C.proj).app _ a))
    {L₀ : (toBaseHo r' ⋙ baseFunctor (associativeMonoidal C.proj)).Fiber (ordinal 0) ⥤
      (toBaseHo r ⋙ baseFunctor (associativeMonoidal C.proj)).Fiber (ordinal 0)}
    (adj₀ : L₀ ⊣ (hF.homotopyLinearHom hM hN).fibreFunctor) (k) :
    IsIso ((adj₀.homEquiv
      ((act hN.isTensored_homotopy (objectWord _ a)).obj k)
      ((act hM.isTensored_homotopy (objectWord _ a)).obj (L₀.obj k))).symm
      ((act hN.isTensored_homotopy (objectWord _ a)).map (adj₀.unit.app k) ≫
        ((hF.homotopyLinearHom hM hN).compIso hM.isTensored_homotopy
          hN.isTensored_homotopy (objectWord _ a)).inv.app (L₀.obj k))) := by
  have := hM.isDeltaMonoidal.isCoCartesianFibration.quasicategory_nDelta
  obtain ⟨hΦ, b, hb, hab⟩ := exists_isDualPair_of_isDualisable C a ha
  obtain ⟨D, hD⟩ := DualWords.exists_adjunctions hΦ
    (Operators.isOperatorCategory_homotopyIndex C) hb (baseFunctor_obj_deltaUnderlying a)
    (hab.symm (Operators.isOperatorCategory_homotopyIndex C))
  obtain ⟨adjM, hadjM⟩ := hD hM.isTensored_homotopy
  obtain ⟨adjN, hadjN⟩ := hD hN.isTensored_homotopy
  exact D.isIso_leftMate hM.isTensored_homotopy hN.isTensored_homotopy
    (hF.homotopyLinearHom hM hN) adj₀ adjM hadjM adjN hadjN k

end InfinityCat
