/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.PerfectInputs
import Canon.Lemmas.DerivedGeometry.Proofs.DGQCohLimit
import Canon.Lemmas.DerivedGeometry.Proofs.QCohLimit
import Canon.Lemmas.FurtherTheory.InfinityCat.Proofs.PresentedSheaves
import Canon.Lemmas.FurtherNotions.PerfectStacks.ModulesGenerated
import Canon.Lemmas.FurtherNotions.Proofs.PerfectStack.CompactSheaves
import Canon.Lemmas.FurtherNotions.Proofs.PerfectStack.IndPerfect

/-!
# Sheaves by simplicial algebras and by dg algebras

Over a `ℚ`-algebra both simplicial commutative algebras and semifree commutative dg algebras present
animated algebras, and a prestack `Y` has sheaves `QC(Y)` by the first and `QCoh(Y)` by the second.
If one diagram of infinity-categories on animated algebras classifies the modules over both, then
`QC(Y)` and `QCoh(Y)` are equivalent, with the same dualisable objects, and `Y` is a perfect stack
in one sense exactly when it is in the other.

## Main results

* `FurtherTheory.exists_isEquivalence_qcoh_of_diagram`: the equivalence.
* `FurtherTheory.isPerfectStack_iff_of_diagram`: the perfect stacks.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack
open scoped Cardinal

namespace FurtherTheory

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {D : SSet.uliftFunctor.{u + 2, u + 1}.obj (animatedAlgebras k) ⟶ CatInfty.{u + 1}}
  {e₁ : catElements (onSimplicialAlgebras k D) ⟶ _} {e₂ : catElements (onDGAlgebras k D) ⟶ _}

/-- **Sheaves by simplicial algebras and by dg algebras are equivalent** if one diagram on animated
algebras classifies the modules over both kinds of algebras; the dualisable ones are the same. -/
theorem exists_isEquivalence_qcoh_of_diagram
    (h₁ : IsClassifyingEquivalence (onSimplicialAlgebras k D) (modulesProj k) e₁)
    (h₂ : IsClassifyingEquivalence (onDGAlgebras k D) (dgModulesProj k) e₂) (Y : Prestack k) :
    ∃ F : (QC Y : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1}), InfinityCat.IsEquivalence F ∧
      ∀ x, IsDualisable (qcohProj Y) (F.app _ x) ↔ IsDualisable (qcProj Y) x := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  exact exists_isEquivalence_sheaves.{u} (isLocalizationAt_ofSimplicialAlgebraFunctor k)
    (isLocalizationAt_dgToAnimated k) Y (isCoCartesianFamily_simplicialModuleFamilyProj k)
    (isCoCartesianFamily_moduleFamilyProj k) h₁ h₂ (fun c x => by
      obtain ⟨B, rfl⟩ := nerveEquiv.symm.surjective c
      exact (SimplicialModules.compactlyGenerated_algebraModules B).2 x) (fun c x => by
      obtain ⟨R, rfl⟩ := exists_algebraVertex_eq c
      exact (FurtherNotions.PerfectModules.compactlyGenerated_modTensorCategory (R := R)).2 x)

/-- **Perfect stacks by simplicial algebras and by dg algebras are the same** if one diagram on
animated algebras classifies the modules over both kinds of algebras. -/
theorem isPerfectStack_iff_of_diagram
    (h₁ : IsClassifyingEquivalence (onSimplicialAlgebras k D) (modulesProj k) e₁)
    (h₂ : IsClassifyingEquivalence (onDGAlgebras k D) (dgModulesProj k) e₂) {Y : Prestack k} :
    IsPerfectStack Y ↔ IsPerfectQC Y := by
  have := quasicategory_dgAlgebra k
  obtain ⟨F, hF, hd⟩ := exists_isEquivalence_qcoh_of_diagram h₁ h₂ Y
  obtain ⟨hQ, hQ', G, hFG, hGF⟩ := id hF
  have hG : InfinityCat.IsEquivalence G := ⟨hQ', hQ, F, hGF.symm, hFG.symm⟩
  obtain ⟨η⟩ := hGF.nonempty_iso_hoFunctor
  have i (z : (QCoh Y : SSet.{u + 1}) _⦋0⦌) : hoObj (F.app _ (G.app _ z)) ≅ hoObj z :=
    η.app (hoObj z)
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y⟩
  refine ⟨fun h => ?_, fun h => ⟨h.1, ?_⟩⟩
  · obtain ⟨hg, -, hc⟩ := hF.compactlyGenerated_stable h.2.1
      (FurtherNotions.PerfectStack.isStableCategory_and_isCocomplete_qcoh Y).1
    exact isPerfectQC_iff.2 ⟨h.1, hg, fun x => (hc x).symm.trans ((h.2.2.1 _).trans (hd x))⟩
  · obtain ⟨hg, -, hc⟩ := hG.compactlyGenerated_stable h.compact.1
      (SimplicialModules.isStableCategory_qc Y)
    exact ⟨hg, fun z => (hc z).symm.trans ((h.compact.2 _).trans ((hd _).symm.trans
      ⟨Operators.isDualisable_of_iso (C := C) (i z).symm,
        Operators.isDualisable_of_iso (C := C) (i z)⟩)),
      fun _ => FurtherNotions.PerfectStack.isDualisable_iff_isPerfectObject⟩

end FurtherTheory
