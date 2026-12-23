import Canon.Lemmas.FoundationalLemmas.RegularBimodule.Existence
import Canon.Lemmas.InfinityCat.CommutativeModules.RegularEdges
import Canon.Lemmas.InfinityCat.ModuleCategory.AlgebraOfMap
import Canon.Lemmas.InfinityCat.ModuleCategory.BaseAlgebra
import Canon.Lemmas.InfinityCat.ModuleCategory.Presentable
import Canon.Lemmas.InfinityCat.ModuleCategory.TrivialAlgebra

/-!
# The centre of the base

A commutative algebra `B` among presentable infinity-categories is the unit of the presentable
infinity-categories that are linear over `B`.  As a bimodule over itself it is its symmetric
monoidal infinity-category, acting on itself.  So its endofunctors that preserve colimits are its
objects: the centre of the base is the base.

## Main results

* `FurtherTheory.exists_isHochschildCentre_of_trivial`
* `FurtherTheory.exists_base`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  InfinityCat

namespace FurtherTheory

section Section

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [hq : IsSymmetricMonoidal q]
  {U : V ⟶ PrLTensor.{w, u}} (hU : IsOperadMap q PrLTensor.proj.{w, u} U)
  {H : (commutativeAlgebras q) _⦋0⦌}
  (hH : ∀ e, IsCoCartesianEdge q ((algebraSection q H).app (op ⦋1⦌) e)) {D : SSet.{u}}
  {p : D ⟶ NFin.{u}} {c : catElements (PrLTensor.diagram (algebraSection q H ≫ U)) ⟶ D}
  (h : IsClassifyingEquivalence (PrLTensor.diagram (algebraSection q H ≫ U)) p c)

include hU hH h

/-- **The centre of the trivial algebra** consists of its objects: as a bimodule over itself it is
its infinity-category, acting on itself. -/
theorem exists_isHochschildCentre_of_trivial :
    ∃ F : (underlying p : SSet.{u}) ⟶ _, IsHochschildCentre.Through q U (underlyingAssociative q H)
      (associativeMonoidal p) (leftModuleOfFunctor.toAlgebra (associativeMonoidal p) (𝟙 _)) F := by
  have hO := (isOperadMap_algebraSection q H).1
  have hA := isOperadMap_underlyingAssociative H
  obtain ⟨N, hN⟩ := FoundationalLemmas.RegularBimodule.exists_regularBimodule q (onIntervals hA)
  have hM := hN.isModuleCategory_of_section hU hO hH
    ((onIntervals_comp_fst hA).trans (cutNerve_comp_underlyingAssociative H)) h
  have hp := PrLTensor.isSymmetricMonoidal_of_isClassifyingEquivalence
    (isOperadMap_comp_of_section hU hO hH) h
  have sq : IsPullback _ (associativeMonoidal p) p (NDelta.cut.{u} 1) :=
    IsPullback.of_hasPullback _ _
  have hm : IsDeltaMonoidal 1 (associativeMonoidal p) := isDeltaMonoidal_of_isPullback_cut sq hp
  have hM' : IsModuleCategory (moduleDiagram q U N.1) (associativeMonoidal p)
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal p) (𝟙 _)) :=
    ⟨LeftTensored.isLeftTensored_leftModuleOfFunctor hm hm (UnitValue.isMonoidalFunctor_id _),
      hM.2.toAlgebra_id (isCoCartesianFibration_catElementsProj _)⟩
  have := isDeltaMonoidal_of_isPullback_cut (IsPullback.of_hasPullback q (NDelta.cut.{u + 1} 1)) hq
  have hpr := hM'.isPresentablyLeftTensored (IsSymmetricMonoidal.isCoCartesianFibration) hU N.2
  obtain ⟨e, he⟩ := exists_isEquivalence_selfEndofunctors.{w} hm fun T hT =>
    preservesColimitsInEachVariable_of_toAlgebra hm hpr hT
  obtain ⟨i, -⟩ := exists_deltaUnderlying_iso_of_isPullback_cut sq
  obtain ⟨_, _, y, hy, hy'⟩ := he
  obtain ⟨-, _, -⟩ := id hpr
  exact ⟨_, ⟨hq, hU, hA, N, hN, hM'⟩, i.inv ≫ y,
    (isEquivalence_of_isIso i.inv).comp ⟨‹_›, ‹_›, e, hy'.symm, hy.symm⟩, rfl⟩

end Section

section Base

variable {B : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌} {D : SSet.{u}} {p : D ⟶ NFin.{u}}
  {c : catElements (PrLTensor.algebraDiagram B) ⟶ D}
  (h : IsClassifyingEquivalence (PrLTensor.algebraDiagram B) p c)

include h

/-- The infinity-category that `B` classifies is the one of the algebra `B` in its modules. -/
theorem exists_isClassifyingEquivalence_regularAlgebra :
    ∃ c', IsClassifyingEquivalence
      (PrLTensor.diagram (regularAlgebra PrLTensor.proj B ≫ forgetLinear B)) p c' := by
  rw [regularAlgebra_comp_forgetLinear]
  exact ⟨c, h⟩

variable [IsSymmetricMonoidal PrLTensor.proj.{w, u}]
  [IsSymmetricMonoidal (commutativeModulesOver.proj PrLTensor.proj B)]

omit h in
/-- The algebra `B` is the unit of its modules. -/
theorem isCoCartesianEdge_regularAlgebra (e) : IsCoCartesianEdge
    (commutativeModulesOver.proj PrLTensor.proj B) ((regularAlgebra PrLTensor.proj B).app _ e) :=
  commutativeModulesOver.isCoCartesianEdge_regularAlgebra B
    IsSymmetricMonoidal.isCoCartesianFibration e

omit h in
/-- The algebra `B` in its modules is a commutative algebra. -/
theorem isOperadMap_regularAlgebra :
    IsOperadMap (𝟙 _) (commutativeModulesOver.proj PrLTensor.proj B)
      (regularAlgebra PrLTensor.proj B) := by
  refine ⟨regularAlgebra_comp_proj, fun e he => ⟨?_, isCoCartesianEdge_regularAlgebra e⟩⟩
  rw [← NatTrans.comp_app_apply, regularAlgebra_comp_proj]
  exact he.1

/-- **The centre of the base is the base.** -/
theorem exists_base : ∃ H, IsAlgebraOver B H p c ∧ ∃ F : (underlying p : SSet.{u}) ⟶ _,
    IsHochschildCentre (commutativeModulesOver.proj PrLTensor.proj B) (forgetLinear B)
      (underlyingAssociative _ H) (associativeMonoidal p)
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal p) (𝟙 _)) F := by
  obtain ⟨H, hH⟩ := exists_algebraSection_eq (isOperadMap_regularAlgebra (B := B))
  have h' := exists_isClassifyingEquivalence_regularAlgebra h
  rw [← hH] at h'
  have hF := exists_isHochschildCentre_of_trivial (isOperadMap_forgetLinear B)
    (fun e => hH ▸ isCoCartesianEdge_regularAlgebra e) h'.choose_spec
  exact ⟨H, isAlgebraOver_base hH h, hF.imp fun _ h => ⟨h, .inr ⟨B, rfl⟩⟩⟩

end Base

end FurtherTheory
