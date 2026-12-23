import Canon.Lemmas.InfinityCat.TrivialAlgebraMap
import Canon.Lemmas.FurtherNotions.Proofs.LinearPresentable.BaseBar
import Canon.Lemmas.FurtherNotions.Proofs.LinearPresentable.Centre
import Canon.Models.FurtherNotions.EnvelopingAlgebra.TruthPairing
import Canon.FurtherNotions.SelfPairing

/-!
# The trace of the base

A commutative algebra `B` in `Pr^L` is the unit of the presentable infinity-categories that are
linear over `B`.  So it is its own trace, by a functor out of the bar construction of its two
actions on itself.

## Main results

* `FurtherNotions.LinearPresentable.exists_isSelfPairing_of_trivial`
* `FurtherNotions.LinearPresentable.exists_isSelfPairing_base`
* `FurtherNotions.LinearPresentable.exists_isSelfPairing_unit`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  InfinityCat
open FurtherTheory

namespace FurtherNotions.LinearPresentable

/-- **The trivial algebra is its own trace**, by a functor out of the bar construction of its
infinity-category, which acts on itself from both sides. -/
theorem exists_isSelfPairing_of_trivial {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    [hq : IsSymmetricMonoidal q] {U : V ⟶ PrLTensor.{w, u}} (hU : IsOperadMap q PrLTensor.proj U)
    {H : (commutativeAlgebras q) _⦋0⦌}
    (hH : ∀ e, IsCoCartesianEdge q ((algebraSection q H).app (op ⦋1⦌) e)) {D : SSet.{u}}
    {p : D ⟶ NFin.{u}} {c : catElements (PrLTensor.diagram (algebraSection q H ≫ U)) ⟶ D}
    (h : IsClassifyingEquivalence (PrLTensor.diagram (algebraSection q H ≫ U)) p c) :
    ∃ (T : SSet.{u}) (P : _ ⟶ T) (e : (underlying p : SSet.{u}) ⟶ T), IsEquivalence e ∧
      IsSelfPairing.Through q U (underlyingAssociative q H)
        ((algebraSection q H).app _ (NFin.pt 1)) (associativeMonoidal p)
          (rightModuleOfFunctor.toAlgebra (associativeMonoidal p) (𝟙 _))
          (leftModuleOfFunctor.toAlgebra (associativeMonoidal p) (𝟙 _)) P := by
  have hO := (isOperadMap_algebraSection q H).1
  obtain ⟨_, hM, -⟩ := exists_isHochschildCentre_of_trivial hU hH h
  obtain ⟨f, hf⟩ := BaseBar.exists_isClassifyingEquivalence
    (PrLTensor.isSymmetricMonoidal_of_isClassifyingEquivalence
      (isOperadMap_comp_of_section hU hO hH) h) h
  obtain ⟨T, P, hP⟩ := TruthPairing.exists_isConeFunctor_of_isClassifyingEquivalence hf
  have hx : (nerveMap TrivialTrace.cone.{u + 1}).app (op ⦋0⦌) barConeApex =
    NFin.ofULift.app _ ⟨NFin.pt 1⟩ := ComposableArrows.ext₀ rfl
  obtain ⟨e, he⟩ : ∃ e : categoryOf U ((algebraSection q H).app _ (NFin.ofULift.app _ ⟨NFin.pt 1⟩))
      ⟶ T, IsEquivalence e := hx ▸ IsConeFunctor.exists_isEquivalence
        (U := U) (c := nerveMap TrivialTrace.cone ≫ algebraSection q H) hP
  have := h.1.1
  have := (isCoCartesianFibration_catElementsProj
    (PrLTensor.diagram (algebraSection q H ≫ U))).1
  obtain ⟨_, _, g, hg, hg'⟩ :=
    (isEquivalence_fibreInclusion _ (NFin.pt 1)).comp (h.2.isEquivalence_fibreMap (NFin.pt 1))
  have hge : IsEquivalence g := ⟨‹_›, ‹_›, _, hg'.symm, hg.symm⟩
  exact ⟨T, P, g ≫ e, hge.comp he, hM, _, isHochschildTrace_of_isCoCartesianEdge hq hO hH,
    congrArg ((algebraSection q H).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl), hP⟩

/-- **The trace of the base is the base.** -/
theorem exists_isSelfPairing_base {B : (commutativeAlgebras PrLTensor.proj.{w, w + 1}) _⦋0⦌}
    {D : SSet.{w + 1}} {p : D ⟶ NFin.{w + 1}} {c : catElements (PrLTensor.algebraDiagram B) ⟶ D}
    (h : IsClassifyingEquivalence (PrLTensor.algebraDiagram B) p c) :
    ∃ H, IsAlgebraOver B H p c ∧ ∃ (T : SSet.{w + 1}) (P : _ ⟶ T)
      (e : (underlying p : SSet.{w + 1}) ⟶ T), IsEquivalence e ∧
        IsSelfPairing (commutativeModulesOver.proj PrLTensor.proj B) (forgetLinear B)
          (underlyingAssociative _ H) ((algebraSection _ H).app _ (NFin.pt 1))
            (associativeMonoidal p) (rightModuleOfFunctor.toAlgebra (associativeMonoidal p) (𝟙 _))
            (leftModuleOfFunctor.toAlgebra (associativeMonoidal p) (𝟙 _)) P := by
  have := isSymmetricMonoidal_prLTensor.{w}
  have := isSymmetricMonoidal B
  obtain ⟨H, hH⟩ := exists_algebraSection_eq (isOperadMap_regularAlgebra (B := B))
  have h' := exists_isClassifyingEquivalence_regularAlgebra h
  rw [← hH] at h'
  obtain ⟨T, P, e, he, hP⟩ := exists_isSelfPairing_of_trivial (isOperadMap_forgetLinear B)
    (fun e => hH ▸ isCoCartesianEdge_regularAlgebra e) h'.choose_spec
  exact ⟨H, isAlgebraOver_base hH h, T, P, e, he, hP, .inr ⟨B, rfl⟩⟩

/-- **In `Pr^L` the trace of the unit is the unit.** -/
theorem exists_isSelfPairing_unit :
    ∃ (H : (commutativeAlgebras PrLTensor.proj.{w, w + 1}) _⦋0⦌) (A M N T : SSet.{w + 1})
      (p : A ⟶ NDelta.{w + 1} 1) (r : M ⟶ A) (l : N ⟶ A) (P : pullback r l ⟶ T),
      (∀ e, IsCoCartesianEdge PrLTensor.proj ((algebraSection _ H).app (op ⦋1⦌) e)) ∧
        IsSelfPairing PrLTensor.proj (𝟙 _) (underlyingAssociative _ H)
          ((algebraSection _ H).app _ (NFin.pt 1)) p r l P := by
  have := isSymmetricMonoidal_prLTensor.{w}
  obtain ⟨O, hO, h⟩ := exists_isTrivial PrLTensor.proj.{w, w + 1}
  obtain ⟨H, rfl⟩ := exists_algebraSection_eq (q := PrLTensor.proj.{w, w + 1}) (O := O) ⟨hO,
    fun e he => ⟨(congrArg (fun φ : NFin ⟶ NFin => NFin.IsInertEdge (φ.app _ e)) hO).mpr he.1,
      h e⟩⟩
  have hp := isCoCartesianFibration_catElementsProj
    (PrLTensor.diagram (algebraSection PrLTensor.proj.{w, w + 1} H ≫ 𝟙 _))
  have := hp.1
  obtain ⟨T, P, -, -, hP⟩ := exists_isSelfPairing_of_trivial
    (U := 𝟙 _) ⟨Category.id_comp _, fun _ => id⟩ h ⟨hp, CatTransfer.isEquivalenceOver_refl _⟩
  exact ⟨H, _, _, _, T, _, _, _, P, h, hP, .inl rfl⟩

end FurtherNotions.LinearPresentable
