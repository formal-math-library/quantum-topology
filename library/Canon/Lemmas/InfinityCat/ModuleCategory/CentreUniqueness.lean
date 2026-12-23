import Canon.InfinityCat.EnvelopingAlgebra.Commutative
import Canon.Lemmas.FoundationalLemmas.RegularBimodule.Existence
import Canon.Lemmas.InfinityCat.ModuleCategory.CentreExistence
import Canon.Lemmas.InfinityCat.ModuleCategory.EquivalentModules
import Canon.Lemmas.InfinityCat.ModuleCategory.LinearEndofunctors

/-!
# Existence and uniqueness of centres

An associative algebra is a module over its enveloping algebra in one way only, up to equivalence.
So the left-tensored infinity-category that it is as a bimodule over itself is determined up to
equivalence, and with it the centre.

## Main results

* `FurtherTheory.exists_isHochschildCentre`
* `FurtherTheory.IsSelfBimodule.exists_isEquivalenceOver`
* `FurtherTheory.IsHochschildCentre.Through.exists_isEquivalence`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat

namespace FurtherTheory

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {U : V ⟶ PrLTensor.{w, u}}
  {T T' M M' : SSet.{u}} {p : T ⟶ NDelta.{u} 1} {r : M ⟶ T} {p' : T' ⟶ NDelta.{u} 1} {r' : M' ⟶ T'}

/-- **The linear endofunctors of an algebra as a bimodule over itself do not depend on the
left-tensored infinity-category that it is.** -/
theorem exists_isEquivalence_endofunctors [IsSymmetricMonoidal q]
    {A : {A : NDelta.{u + 1} 1 ⟶ associativeMonoidalTotal q //
      IsDeltaAlg (𝟙 _) (associativeMonoidal q) A}} {N N'}
    (hN : IsRegularBimodule q A N) (hr : IsModuleCategory (moduleDiagram q U N.1) p r)
    (hN' : IsRegularBimodule q A N') (hr' : IsModuleCategory (moduleDiagram q U N'.1) p' r') :
    ∃ z : (cocontinuousLinearFunctors.{w} p r r : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p' r' r', IsEquivalence z := by
  have := quasicategory_nDelta_one.{u}
  obtain ⟨m, t, hm, ht, hmt⟩ := (hr.of_isRegularBimodule hN hN').exists_isEquivalenceOver hr'
  have := hr.1.isIsofibration.1
  have := hr.1.isIsofibration.2.1
  have := hr'.1.isIsofibration.1
  have := hr'.1.isIsofibration.2.1
  exact hr.1.exists_isEquivalence_cocontinuousLinearFunctors hr'.1 ht.isEquivalence
    hm.isEquivalence ht.1 hmt

variable {A : assNerve.{u + 1} ⟶ V} {Z Z' : SSet.{u}} {F : Z ⟶ (ihom M).obj M}
  {F' : Z' ⟶ (ihom M').obj M'}

/-- The linear endofunctors of an algebra as a bimodule over itself are its centre. -/
theorem isHochschildCentre_ι [hq : IsSymmetricMonoidal q] (hU : IsOperadMap q PrLTensor.proj U)
    (hA : IsOperadMap AssociativeCut.forgetMap q A) {N}
    (hN : IsRegularBimodule q (onIntervals hA) N)
    (hr : IsModuleCategory (moduleDiagram q U N.1) p r) :
    IsHochschildCentre.Through q U A p r (cocontinuousLinearFunctors.{w} p r r).ι :=
  have := hr.1.isIsofibration.2.2.1
  have : Quasicategory (cocontinuousLinearFunctors.{w} p r r : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex (InfinityCat.linearFunctors p r r) _
  ⟨⟨hq, hU, hA, N, hN, hr⟩, 𝟙 _, isEquivalence_of_isIso _, Category.id_comp _⟩

/-- **Every algebra has a centre.** -/
theorem exists_isHochschildCentre [IsSymmetricMonoidal q] (hU : IsOperadMap q PrLTensor.proj U)
    (hA : IsOperadMap AssociativeCut.forgetMap q A) :
    ∃ (T M Z : SSet.{u}) (p : T ⟶ NDelta.{u} 1) (r : M ⟶ T) (F : Z ⟶ (ihom M).obj M),
      IsHochschildCentre.Through q U A p r F := by
  obtain ⟨N, hN⟩ := FoundationalLemmas.RegularBimodule.exists_regularBimodule q (onIntervals hA)
  obtain ⟨T, M, p, r, hr⟩ := exists_isModuleCategory hU N
  exact ⟨T, M, _, p, r, _, isHochschildCentre_ι hU hA hN hr⟩

/-- **The left-tensored infinity-category is unique** up to equivalence. -/
theorem IsSelfBimodule.exists_isEquivalenceOver (h : IsSelfBimodule q U A p r)
    (h' : IsSelfBimodule q U A p' r') :
    ∃ (m : M ⟶ M') (t : T ⟶ T'), IsEquivalenceOver (r ≫ p) (r' ≫ p') m ∧
      IsEquivalenceOver p p' t ∧ AreNaturallyEquivalentOver p' (m ≫ r') (r ≫ t) :=
  have := h.isSymmetricMonoidal
  let ⟨_, hN, hr⟩ := h.exists_bimodule
  let ⟨_, hN', hr'⟩ := h'.exists_bimodule
  (hr.of_isRegularBimodule hN hN').exists_isEquivalenceOver hr'

/-- **The centre is unique** up to equivalence. -/
theorem IsHochschildCentre.Through.exists_isEquivalence (h : IsHochschildCentre.Through q U A p r F)
    (h' : IsHochschildCentre.Through q U A p' r' F') : ∃ z : Z ⟶ Z', IsEquivalence z := by
  obtain ⟨h, e, he, -⟩ := h
  obtain ⟨h', e', ⟨_, _, j, hj, hj'⟩, -⟩ := h'
  have := h.isSymmetricMonoidal
  obtain ⟨_, hN, hr⟩ := h.exists_bimodule
  obtain ⟨_, hN', hr'⟩ := h'.exists_bimodule
  obtain ⟨z, hz⟩ := exists_isEquivalence_endofunctors hN hr hN' hr'
  exact ⟨e ≫ z ≫ j, he.comp (hz.comp ⟨‹_›, ‹_›, e', hj'.symm, hj.symm⟩)⟩

end FurtherTheory
