import Canon.Lemmas.LanglandsStatement.SpectralAction.Proofs.SheavesOfSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.LanglandsFunctors

/-!
# Langlands functors and sheaves over the Ran space

Half-twisted crystals and sheaves on the local systems both give sheaves over the Ran space with
their sections of colours.  A Langlands functor keeps these sheaves, and this determines it.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.areNaturallyEquivalent_ranSheaves_of_hasLanglandsLaws`: a Langlands
  functor keeps the sheaves over the Ran space.
* `SatakeTheory.CoarseFunctor.areNaturallyEquivalent_of_ranSheaves`: functors to sheaves on the local
  systems are determined by their sheaves over the Ran space.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial CartesianMonoidalCategory InfinityCat
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory
  DerivedGeometry.Prestack SatakeTheory.Tori
open LanglandsTheory.ModuleLabels (fromTupleSheaves)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] quasicategory_fibre

section

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k}
  {t : newColours (representationFamily.proj X BG) ⟶ representationFamily X BG}
  (ht : t ≫ representationFamily.proj X BG =
    pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
  (ht' : IsTransportOf (representationFamily.proj X BG) LabelledOperator.coloursIso.hom
    (pullback.snd _ _) (pullback.fst _ _) t)
  {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hj : InfinityCat.IsEquivalence j)
  {Y : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ spectralFamily.keepColours X BG)}
  (hY : InfinityCat.IsFullyFaithful (fibreMap Y.map Y.map_proj
    (nerveEquiv.symm (PlainOperator.moduleObject 0))))
  {μ : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ QCoh (ranSpread X BG)}
  (hμ : Y.HasColourSections ht j μ)

include ht' hj hY hμ

/-- **Functors to sheaves on the local systems are determined by their sheaves over the Ran
space.** -/
theorem areNaturallyEquivalent_of_ranSheaves {C : SSet.{u + 1}} [Quasicategory C]
    {c c' : C ⟶ QCoh (localSystems X BG)} (h : AreNaturallyEquivalent (c ≫ μ) (c' ≫ μ)) :
    AreNaturallyEquivalent c c' := by
  have := quasicategory_colourSectionsOver (isCoCartesianFibration_representationFamily X BG)
    (PlainOperator.moduleObject 0)
  have := hj.1
  have := hj.2.1
  have e (c : C ⟶ QCoh (localSystems X BG)) : Y.HasColourSections ht (c ≫ j) (c ≫ μ) := by
    have := AreNaturallyEquivalent.comp_left hμ c
    rwa [← Category.assoc, ← Category.assoc c j] at this
  have h' := Y.areNaturallyEquivalent_sections ht ht' Y (e c) (e c') h
  exact areNaturallyEquivalent_of_isFullyFaithful hj.isFullyFaithful
    (areNaturallyEquivalent_of_isFullyFaithful hY h')

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {t : newColours (representationFamily.proj X BG) ⟶ representationFamily X BG}
  {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌} {O : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}

/-- **A Langlands functor keeps the sheaves over the Ran space** with given sections of colours. -/
theorem areNaturallyEquivalent_ranSheaves_of_hasLanglandsLaws (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    (hS : IsSatakeMap P Pd η S) {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    {Ψ : (QCoh (point k) : SSet.{u + 1}) ⟶ halfTwisted L}
    (hΨ : IsTensorWith A.1 (underlyingPullback (toPoint (squareRootGerbe L).deRham))
      (Ψ ≫ (halfTwisted L).ι)) (hΨc : IsRightAdjointOn Ψ (𝟙 _) coeff)
    (hA : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} A)
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : HasLanglandsLaws η S coeff c)
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
    (hje : InfinityCat.IsEquivalence j)
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
    (hO : sheafClass O = 1)
    (YA : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A))
    (YB : OrbitEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X BG) (j.app _ O))
    (hV : HasRestrictionValues (fromTupleSheaves X BG) YB.toColourEmbedding)
    (ht : t ≫ representationFamily.proj X BG =
      pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
    (ht' : IsTransportOf (representationFamily.proj X BG) LabelledOperator.coloursIso.hom
      (pullback.snd _ _) (pullback.fst _ _) t)
    {μA : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (ranSpread X BG)}
    (hμA : YA.HasColourSections ht i μA)
    {μO : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ QCoh (ranSpread X BG)}
    (hμO : YB.HasColourSections ht j μO) : AreNaturallyEquivalent (c ≫ μO) μA := by
  obtain ⟨χ', hχ', i', hi', h⟩ :=
    equivalent_sections_of_hasLanglandsLaws hG hGd hη hS hΨ hΨc hA hc hje hj hO YB hV
  obtain ⟨YA'⟩ := nonempty_orbitEmbedding_satakeFamily hG hχ' hGd hη hS.1 (i'.app _ A)
  have := quasicategory_colourSectionsOver (isCoCartesianFibration_representationFamily X BG)
    (PlainOperator.moduleObject 0)
  have e : YB.HasColourSections ht (c ≫ j) (c ≫ μO) := by
    have := AreNaturallyEquivalent.comp_left hμO c
    rwa [← Category.assoc, ← Category.assoc c j] at this
  have h' := (h YA').symm.trans (equivalent_sections_of_isDetRatio hG hS.1 hi' hi YA' YA)
  rw [← Category.assoc] at h'
  exact YB.areNaturallyEquivalent_ranSheaves ht ht' YA.toColourEmbedding e hμA h'

end SatakeTheory.CoarseFunctor

end
