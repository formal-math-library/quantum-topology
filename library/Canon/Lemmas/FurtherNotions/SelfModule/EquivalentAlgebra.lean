import Canon.Lemmas.FurtherTheory.LeftTensored.LocallyCoCartesian
import Canon.Lemmas.FoundationalLemmas.LocalizationExistence
import Canon.Lemmas.InfinityCat.CatTransfer.DescendedSegal
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.IsofibrationEquivalence
import Canon.Lemmas.InfinityCat.LeftModuleFamily.StepTrivialFibration
import Canon.Lemmas.FurtherNotions.SelfModule.ChangeOfAlgebra
import Canon.Lemmas.FurtherNotions.SelfModule.PresentableRestriction

/-!
# Modules over equivalent symmetric monoidal infinity-categories

Let `c : V ⟶ W` be an equivalence of symmetric monoidal infinity-categories.  Modules in presentable
infinity-categories are carried along `c`: `c` is a section of a trivial fibration followed by a
trivial fibration, and modules can be pulled back along the first and composed with the second.

## Main results

* `FurtherNotions.exists_isPresentableCommutativeModule_of_isEquivalenceOver`: a module over `V` is
  equivalent to a module over `W`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

variable {V W M : SSet.{u}} {q : V ⟶ NFin.{u}} {qW : W ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit}
  {r : M ⟶ V} {c : V ⟶ W}

/-- An equivalence over a base is a section of a trivial fibration followed by a trivial
fibration. -/
theorem exists_trivial_fibrations {S : SSet.{u}} [Quasicategory S] {p : V ⟶ S} {p' : W ⟶ S}
    (hp : IsCoCartesianFibration p) (hp' : IsCoCartesianFibration p')
    (hc : IsEquivalenceOver p p' c) :
    ∃ (Z : SSet.{u}) (j : V ⟶ Z) (a : Z ⟶ V) (b : Z ⟶ W), j ≫ a = 𝟙 V ∧ j ≫ b = c ∧
      a ≫ p = b ≫ p' ∧ (MorphismProperty.monomorphisms SSet.{u}).rlp a ∧
        (MorphismProperty.monomorphisms SSet.{u}).rlp b := by
  have := hp.1
  have := hp'.1
  have : Quasicategory V := quasicategory_of_innerFibration p
  have : Quasicategory W := quasicategory_of_innerFibration p'
  have h₁ := (isIsofibration_of_isCoCartesianFibration hp').of_isPullback
    (IsPullback.of_hasPullback p p').flip
  have h₂ := (isIsofibration_of_isCoCartesianFibration hp).of_isPullback
    (IsPullback.of_hasPullback p p')
  have : Quasicategory (pullback p p') := h₁.1
  have hc₀ : c ≫ p' = p := hc.1
  obtain ⟨Z, j, S', hj, hje, hS⟩ := FoundationalLemmas.exists_isofibration_factorization
    (pullback.lift (𝟙 V) c (by rw [Category.id_comp, hc₀]) : V ⟶ pullback p p')
  have := hje.2.1
  have hS' := (SSet.isIsofibration_iff_infinityCat _).1 hS
  have e₁ : j ≫ S' ≫ pullback.fst p p' = 𝟙 V := by
    rw [← Category.assoc, hj, pullback.lift_fst]
  have e₂ : j ≫ S' ≫ pullback.snd p p' = c := by
    rw [← Category.assoc, hj, pullback.lift_snd]
  refine ⟨Z, j, S' ≫ pullback.fst p p', S' ≫ pullback.snd p p', e₁, e₂, ?_,
    rlp_monomorphisms_of_isIsofibration (hS'.trans h₁) ?_,
    rlp_monomorphisms_of_isIsofibration (hS'.trans h₂) ?_⟩
  · rw [Category.assoc, Category.assoc, pullback.condition]
  · refine hje.of_comp_left ?_
    rw [e₁]
    exact isEquivalence_of_isIso (𝟙 V)
  · refine hje.of_comp_left ?_
    rw [e₂]
    exact hc.isEquivalence

/-- **Change of algebra**: through an equivalence of symmetric monoidal infinity-categories a module
in presentable infinity-categories over the one is equivalent to such a module over the other. -/
theorem exists_isPresentableCommutativeModule_of_isEquivalenceOver
    (h : IsPresentableCommutativeModule.{w} q s r) (hW : IsCoCartesianFibration qW)
    (hc : IsEquivalenceOver q qW c) :
    ∃ (N : SSet.{u}) (s' : N ⟶ NMarked.{u} Unit) (r' : N ⟶ W) (m : M ⟶ N),
      IsPresentableCommutativeModule.{w} qW s' r' ∧ IsEquivalenceOver s s' m ∧
        m ≫ r' = r ≫ c := by
  obtain ⟨hm, -⟩ := id h
  have hq := hm.isSymmetricMonoidal
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := hq.isCoCartesianFibration.1
  have := hW.1
  have := hm.isIsofibration.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have : Quasicategory W := quasicategory_of_innerFibration qW
  obtain ⟨Z, j, a, b, hja, hjb, hab, ha, hb⟩ :=
    exists_trivial_fibrations hq.isCoCartesianFibration hW hc
  have hae := isEquivalence_of_rlp ha
  have hbe := isEquivalence_of_rlp hb
  have haq : InfinityCat.IsIsofibration (a ≫ q) := (isIsofibration_of_rlp ha).trans
    (isIsofibration_of_isCoCartesianFibration hq.isCoCartesianFibration)
  have hZ := FurtherTheory.LeftTensored.isCoCartesianFibration_of_isEquivalence hae
    hq.isCoCartesianFibration rfl haq
  have := hZ.1
  have hje : IsEquivalence j := hae.of_comp_right (by rw [hja]; exact isEquivalence_of_isIso _)
  have hZm : IsSymmetricMonoidal (a ≫ q) := hq.of_isEquivalenceOver hZ
    (hje.isEquivalenceOver_of_isIsofibration
      (isIsofibration_of_isCoCartesianFibration hq.isCoCartesianFibration) haq
        (by rw [← Category.assoc, hja, Category.id_comp]))
  have hT := isPresentableCommutativeModule_restrictAlong h hZm (f := a)
    ⟨rfl, fun e he => (FoundationalLemmas.isCoCartesianEdge_app_iff hae e).2 he⟩
    (isEquivalence_of_rlp (rlp_fibreMap ha rfl (NFin.pt 1))).preservesSmallColimits
  have hN := isPresentableCommutativeModule_comp hT (hq.of_isEquivalenceOver hW hc)
    (t := b) ⟨hab.symm, fun e he => by
      rw [hab] at he hZ
      have := hZ.1
      exact (FoundationalLemmas.isCoCartesianEdge_app_iff hbe e).2 he⟩ hb
  refine ⟨_, _, _, pullback.lift (𝟙 M) (r ≫ j) (by
    rw [Category.id_comp, Category.assoc, hja, Category.comp_id]), hN, ?_, ?_⟩
  · have hf : IsEquivalence (pullback.fst r a) := isEquivalence_of_rlp
      (MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
        (IsPullback.of_hasPullback r a).flip ha)
    refine (hf.of_comp_right ?_).isEquivalenceOver_of_isIsofibration
      (isIsofibration_of_isCoCartesianFibration hm.isCoCartesianFibration)
      (isIsofibration_of_isCoCartesianFibration hN.1.isCoCartesianFibration) ?_
    · rw [pullback.lift_fst]
      exact isEquivalence_of_isIso _
    · rw [pullback.lift_fst_assoc, Category.id_comp]
  · rw [pullback.lift_snd_assoc, Category.assoc, hjb]

end FurtherNotions
