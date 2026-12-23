import Canon.Lemmas.LanglandsTheory.DetRatio.Exists
import Canon.Lemmas.LanglandsStatement.SpectralAction.Proofs.CorepresentingArrow
import Canon.Lemmas.LanglandsStatement.SpectralAction.Proofs.LanglandsSections
import Canon.Lemmas.LanglandsStatement.SpectralAction.Proofs.LocalisationExists
import Canon.Lemmas.LanglandsStatement.SpectralAction.Proofs.OrbitAdjoint
import Canon.Lemmas.LanglandsStatement.SpectralAction.Proofs.SpectralLabelEdges

/-!
# Right adjoints of the actions of representations over the Ran space

Representations of the dual group over the Ran space act on the structure sheaf of the local systems
and on a half-twisted crystal.  The right adjoints of these actions give sheaves over the Ran space,
and a Langlands functor keeps these sheaves.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.2 and 1.6.

## Main results

* `LanglandsStatement.exists_ranSheaves`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial CartesianMonoidalCategory InfinityCat
  DerivedGeometry ClassicalLanglands LanglandsSpectral LanglandsTheory DerivedGeometry.Prestack
  SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)

noncomputable section

namespace LanglandsStatement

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

/-- **The right adjoints of the actions** on the structure sheaf `O` and on a half-twisted crystal
`A` give sheaves over the Ran space.  If `A` corepresents a coefficient, then a Langlands functor
with this coefficient keeps these sheaves, and they determine maps to sheaves on the local
systems. -/
theorem exists_ranSheaves (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
    (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L) (hS : IsSatakeMap P Pd η S)
    {O : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1)
    (A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) :
    ∃ (μO : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ QCoh (ranSpread X BG))
      (μA : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (ranSpread X BG)),
      (∀ T, IsRanAction (spectralFamily.proj X BG) (spectralFamily.keepColours X BG)
        (spectralFamily.fromSheaves X BG) O T ↔ IsLeftAdjoint T μO) ∧
      (∀ {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ)
        {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (satakeFamily.proj hχ S) moduleVertex},
        i ≫ (fibre _ _).ι ≫ pullback.fst _ S =
          globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι →
        ∀ T, IsRanAction (satakeFamily.proj hχ S) (pullback.snd _ S) i A T ↔
          IsLeftAdjoint T μA) ∧
      (∃ Loc, IsLeftAdjoint Loc μO) ∧
      (∀ {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
        {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)},
        IsCorepresentedBy coeff A → IsCompactlyCorepresented coeff → HasLanglandsLaws η S coeff c →
          AreNaturallyEquivalent (c ≫ μO) μA) ∧
      ∀ {C : SSet.{u + 1}} [Quasicategory C] {c c' : C ⟶ QCoh (localSystems X BG)},
        AreNaturallyEquivalent (c ≫ μO) (c' ≫ μO) → AreNaturallyEquivalent c c' := by
  have : Algebra.Smooth k Hd := hGd.1
  have hLS := LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hGd hη
  have hr := isCoCartesianFibration_representationFamily X BG
  have := quasicategory_colourSectionsOver hr (PlainOperator.moduleObject 0)
  have := quasicategory_qcoh (localSystems X BG)
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have := (hB.of_isPullback (IsPullback.of_hasPullback _
    (nerveMap PlainOperator.toHecke.{u + 1}))).1
  obtain ⟨hl, hg⟩ := leftFibrations_chains (X := X) hG
  have hA {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ) :=
    Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hQ {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ) :=
    isCoCartesianFibration_satakeFamily hχ hS.1 (hg L χ hχ) hl (hA hχ)
  obtain ⟨t, ht⟩ := exists_isTransportOf hr LabelledOperator.coloursIso.{u + 1}.hom
    (pullback.fst _ _) (pullback.snd _ _) (IsPullback.of_hasPullback _ _).w
  have := (SectionFamily.isEquivalence_fibreMap_map (π := LabelledOperator.proj)
    (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0))
    (hr.of_isPullback (IsPullback.of_hasPullback _ _))
    (hr.of_isPullback (IsPullback.of_hasPullback _ _).flip)
    (isEquivalenceOver_coloursLast ht.comp_eq ht)).2.1
  -- the structure sheaf
  obtain ⟨j, hje, hj⟩ := exists_moduleSheaves (isEquivalence_fromTupleSheaves X BG)
  rw [← fromSheaves_eq] at hj
  obtain ⟨x₀⟩ := Tori.nonempty_curvePoint X
  obtain ⟨YB, hff, hV⟩ := exists_structureSheafOrbit x₀ hη hLS hO hj
  obtain ⟨μO, hμO⟩ := YB.exists_ranSheaves ht.comp_eq ht j fun _ _ he he' =>
    isCoCartesianEdge_adjoint_spectralFamily hV _ he' he
  -- the half-twisted crystal
  have hi' {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ)
      {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (satakeFamily.proj hχ S) moduleVertex}
      (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ S =
        globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι) :
      ∃ i' : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
          (nerveEquiv.symm (PlainOperator.moduleObject 0)),
        i' ≫ (fibre _ _).ι ≫ pullback.fst _ _ = i ≫ (fibre _ _).ι ∧
          i' ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
            globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι := by
    obtain ⟨a, ha⟩ := exists_plainFibre_iso (QA := satakeFamily.proj hχ S) moduleVertex_eq
    have h : (i ≫ a.inv) ≫ (fibre _ _).ι ≫ pullback.fst _ _ = i ≫ (fibre _ _).ι := by
      rw [← ha, Category.assoc, Iso.inv_hom_id_assoc]
    exact ⟨i ≫ a.inv, h, by simpa only [Category.assoc] using
      (congrArg (· ≫ pullback.fst _ S) h).trans ((Category.assoc _ _ _).trans hi)⟩
  obtain ⟨χ₀, hχ₀⟩ := exists_isDetRatio.{u, u + 1} hG hL
  obtain ⟨i₀, hi₀⟩ := exists_fromBunSheaves_plain (hχ := hχ₀) hS.1.choose
  obtain ⟨Y₀⟩ := nonempty_orbitEmbedding_satakeFamily hG hχ₀ hGd hη hS.1 (i₀.app _ A)
  have := ((hQ hχ₀).of_isPullback (IsPullback.of_hasPullback _
    (nerveMap PlainOperator.toHecke.{u + 1}))).1
  obtain ⟨μA, hμA⟩ := Y₀.exists_ranSheaves ht.comp_eq ht i₀ fun _ _ he he' =>
    isCoCartesianEdge_adjoint_of_labels hS.1 hS.2.1 (hg L χ₀ hχ₀) hl (hA hχ₀) Y₀ _ he' he
  refine ⟨μO, μA, fun T => ?_, fun {χ} hχ {i} hi T => ?_, ?_, fun {coeff c} hA' hc' hc => ?_,
    fun {C} _ {c c'} h => ?_⟩
  · exact isRanAction_iff_isLeftAdjoint hB hj YB ht.comp_eq ht
      (spectralFamily.keepColours_proj X BG) (isCoCartesianEdge_spectralFamily_keepColours X BG)
      (identifiesFibre_spectralFamily X BG)
      (fun _ _ he he' => isCoCartesianEdge_adjoint_spectralFamily hV _ he' he) hμO
  · obtain ⟨i', hi₁, hi₂⟩ := hi' hχ hi
    obtain ⟨YA⟩ := nonempty_orbitEmbedding_satakeFamily hG hχ hGd hη hS.1 (i'.app _ A)
    have := ((hQ hχ).of_isPullback (IsPullback.of_hasPullback _
      (nerveMap PlainOperator.toHecke.{u + 1}))).1
    obtain ⟨μ, hμ⟩ := YA.exists_ranSheaves ht.comp_eq ht i' fun _ _ he he' =>
      isCoCartesianEdge_adjoint_of_labels hS.1 hS.2.1 (hg L χ hχ) hl (hA hχ) YA _ he' he
    have e := Y₀.areNaturallyEquivalent_ranSheaves ht.comp_eq ht YA.toColourEmbedding hμA hμ
      (equivalent_sections_of_isDetRatio hG hS.1 hi₀ hi₂ Y₀ YA)
    exact isRanAction_iff_isLeftAdjoint (hQ hχ) hi₁ YA ht.comp_eq ht
      (satakeFamily_colours_proj hχ hS.1)
      (isCoCartesianEdge_satakeFamily_colours hχ hS.1 (hg L χ hχ) hl (hA hχ))
      (fun f hs hact hb => identifiesFibre_satakeFamily hχ hS.1 (hg L χ hχ) hl (hA hχ)
        (identifiesFibre_forgetting hχ (hg L χ hχ) hl (hA hχ) f hs hact hb))
      (fun _ _ he he' =>
        isCoCartesianEdge_adjoint_of_labels hS.1 hS.2.1 (hg L χ hχ) hl (hA hχ) YA _ he' he)
      ((e.comp_right _).trans hμ)
  · exact (exists_isLeftAdjoint_of_colourSections hη hLS hj YB.toColourEmbedding hV ht.comp_eq ht
      hμO).2
  · obtain ⟨Ψ, hΨ, hΨc⟩ := id hA'
    exact areNaturallyEquivalent_ranSheaves_of_hasLanglandsLaws hG hGd hη hS hΨ hΨc
      (hA'.isCardinalCompact hc') hc hi₀ hje hj hO Y₀ YB hV ht.comp_eq ht hμA hμO
  · exact areNaturallyEquivalent_of_ranSheaves ht.comp_eq ht hje (hff _) hμO h

end LanglandsStatement

end
