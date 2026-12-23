import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Fibrations
import Canon.Lemmas.LanglandsTheory.SpectralFibre.FromSheaves
import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.SatakeLift
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursLeft
import Canon.Lemmas.LanglandsStatement.LanglandsLaws

/-!
# Langlands functors preserve colimits

For a connected reductive group on a smooth projective curve and a Satake map over the operators,
a Langlands functor preserves small colimits: it underlies a map of families that does so over
the module without labels, and the fibres there are half-twisted crystals and sheaves.

## Main results

* `LanglandsTheory.HasLanglandsLaws.preservesSmallColimits`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory AlgebraicGeometry InfinityCat
  DerivedGeometry ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
open LanglandsSpectral (globalProjection)

namespace LanglandsTheory

/-- **A Langlands functor preserves small colimits**, for a connected reductive group on a smooth
projective curve and a Satake map over the operators. -/
theorem HasLanglandsLaws.preservesSmallColimits {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
    {L : StackLine (bunStack X (hopfGroup k H))} (hH : HopfAlgebra.IsReductive k H)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : S ≫ automorphicFamily.proj k H X = representationFamily.proj X BG)
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
    (h : HasLanglandsLaws η S coeff c) : SSet.PreservesSmallColimits.{u} c := by
  obtain ⟨χ, hχ, Φ, e, ⟨⟨_, _, hcol⟩, -, -, -, -, he, hc⟩, -⟩ := h
  have := quasicategory_dgAlgebra k
  have := LanglandsSpectral.quasicategory_moduleBase k
  have : InnerFibration (globalProjection χ hχ) :=
    LanglandsSpectral.innerFibration_proj_of_leftFibration _ _
      (LanglandsSpectral.leftFibrations_globalOperations χ hχ
        ((leftFibrations_chains hH).2 L χ hχ))
      (isCoCartesianFibration_moduleFamilyProj k)
      (LanglandsSpectral.hasPartitionExtensions_moduleFamilyProj k)
  have hE := isEquivalence_moduleVertex_lift hS he
  have hB := SpectralFibre.isEquivalence_fromSheaves X BG
  have := hE.1
  have := hE.2.1
  have := hB.1
  have := hB.2.1
  have : Quasicategory (fibre (spectralFamily.proj X BG) moduleVertex : SSet.{u + 1}) := hB.2.1
  obtain ⟨g, hg, hg'⟩ := hB.2.2
  have hgeq : IsEquivalence g := ⟨hB.2.1, hB.1, _, hg'.symm, hg.symm⟩
  have h₁ : SSet.PreservesSmallColimits.{u} (c ≫ spectralFamily.fromSheaves X BG) :=
    (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent hc).1
      (PresentableObj.preservesSmallColimits_comp (IsEquivalence.preservesSmallColimits hE)
        (hcol moduleVertex))
  have h₂ := PresentableObj.preservesSmallColimits_comp h₁ (IsEquivalence.preservesSmallColimits.{u} hgeq)
  have h₃ : AreNaturallyEquivalent c ((c ≫ spectralFamily.fromSheaves X BG) ≫ g) := by
    simpa using hg.comp_left c
  exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent h₃).2 h₂

end LanglandsTheory

end
