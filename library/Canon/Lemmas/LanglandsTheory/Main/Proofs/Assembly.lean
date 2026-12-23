import Canon.LanglandsStatement.VacuumCoefficient.Proofs
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.LanglandsTheory.Main.Proofs.IndExtension
import Canon.Lemmas.LanglandsTheory.SpectralFibration.Fibration
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.ParabolicClause
import Canon.Lemmas.LanglandsStatement.LanglandsFunctorLaws
import Canon.LanglandsStatement.LocalSystem.NilpotentSupport

/-!
# The geometric Langlands equivalence from its inputs

The classifying stack, ind-coherent sheaves with nilpotent support with their functor to
quasi-coherent sheaves and the data of the vacuum coefficient exist.  An equivalence into one
Ind-completion that is a Langlands functor gives one into every other, since Ind-completions are
equivalent over quasi-coherent sheaves.  So the statement on the equivalence follows from a Satake
functor and, for each, one such equivalence.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.6.

## Main results

* `LanglandsTheory.hasLanglandsLaws_congr`, `LanglandsTheory.hasLanglandsLawsFor_congr`: invariance
  under natural equivalence of the functor.
* `LanglandsTheory.mainEquivalence_of_inputs`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  ClassicalLanglands HopfAlgebra DerivedGeometry InfinityCat LanglandsStatement

namespace LanglandsTheory

section Congruence

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  [SSet.Quasicategory (fibre (spectralFamily.proj X BG) moduleVertex : SSet.{u + 1})]
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  {c c' : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}

/-- A functor naturally equivalent to one with the laws of a Langlands functor for a ratio of
relative determinants has them. -/
theorem hasLanglandsLawsFor_congr {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    (h : HasLanglandsLawsFor η S hχ coeff c) (hc : AreNaturallyEquivalent c c') :
    HasLanglandsLawsFor η S hχ coeff c' := by
  obtain ⟨Φ, e, ⟨hΦ, h₁, h₂, h₃, h₄, h₅, h₆⟩, hG⟩ := h
  exact ⟨Φ, e, ⟨hΦ, h₁, h₂, h₃, h₄, h₅, h₆.trans (hc.comp_right _)⟩, hG⟩

/-- A functor naturally equivalent to one with the laws of a Langlands functor has them. -/
theorem hasLanglandsLaws_congr (h : HasLanglandsLaws η S coeff c)
    (hc : AreNaturallyEquivalent c c') : HasLanglandsLaws η S coeff c' := by
  obtain ⟨χ, hχ, h⟩ := h
  exact ⟨χ, hχ, hasLanglandsLawsFor_congr h hc⟩

end Congruence

/-- **The geometric Langlands equivalence from its inputs**: a Satake functor and, for each, an
equivalence into one Ind-completion that is a Langlands functor. -/
theorem mainEquivalence_of_inputs (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (θ : X.left.Modules) (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hG : HopfAlgebra.IsReductive k H) [ConnectedSpace (PrimeSpectrum H)]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (P : HopfAlgebra.Pinning k H Λ)
    (Hd : Type u) [CommRing Hd] [HopfAlgebra k Hd] (hGd : HopfAlgebra.IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)]
    (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)) (hdual : P.IsDual Pd)
    (hS : ∀ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η →
      ∃ S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}),
        IsSatakeMap (H := H) (X := X) P.toBorelTorus Pd.toBorelTorus η S)
    (hE : ∀ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η →
      let B := bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      let T := ((Spec (CommRingCat.of (AddMonoidAlgebra k Λ))).asOver (Spec (CommRingCat.of k)))
      ∀ L : StackLine B, IsDetLine L →
      ∀ (F : SchemeTorsor T X)
        (χN : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
          (ClassicalPrestack.affineLine k).toBasedCategory)
        (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
        (d : ℤ),
        IsRhoTorsor P.toBorelTorus θ F → IsExtensionCharacter P F χN →
        IsExponentialCrystal e →
        (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := X)
          (F := F)).IsSmoothOfDimension d →
        let N := bunUnipotentStack P.toBorelTorus X F
        let p : N.toBasedCategory ⥤ᵇ B.toBasedCategory :=
          bunUnipotentToBunGroup P.toBorelTorus X F
        ∀ (V : ModuleCat.{u} k) [Module.Invertible k V]
          (i : StackLine.Iso ((StackLine.constant N V).tensor (StackLine.constant N V))
            (L.pullback p)),
          let pStar : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh N.deRham :=
            (halfTwisted L).ι ≫
              Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (rootSection p i))
          let expChar := (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χN)).app _ e
          ∀ coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k),
            IsTwistedCohomology pStar expChar (2 * d) coeff →
            IsVectLinear coeff → SSet.PreservesSmallColimits.{u} coeff →
            IsCompactlyCorepresented coeff →
            ∀ S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}),
              IsSatakeMap (H := H) (X := X) P.toBorelTorus Pd.toBorelTorus η S →
              ∃ (I : SSet.{u + 1})
                (j : (Prestack.supportedCoherent (localSystems X BG) (nilpotentSupport X Hd η) :
                  SSet.{u + 1}) ⟶ I)
                (Ψ : I ⟶ Prestack.QCoh (localSystems X BG))
                (E : (halfTwisted L : SSet.{u + 1}) ⟶ I),
                IsIndCompletion.{u} j ∧ SSet.PreservesSmallColimits.{u} Ψ ∧
                  AreEquivalentFunctors (j ≫ Ψ)
                    (Prestack.supportedCoherent (localSystems X BG) (nilpotentSupport X Hd η)).ι ∧
                  InfinityCat.IsEquivalence E ∧ HasLanglandsLaws η S coeff (E ≫ Ψ :)) :
    (∃ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η) ∧
    ∀ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η →
      let LS := localSystems X BG
      let C := Prestack.supportedCoherent LS (nilpotentSupport X Hd η)
      (∃ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I) (Ψ : I ⟶ Prestack.QCoh LS),
        IsIndCompletion.{u} j ∧ SSet.PreservesSmallColimits.{u} Ψ ∧
          AreEquivalentFunctors (j ≫ Ψ) C.ι) ∧
      (∃ S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}),
        IsSatakeMap (H := H) (X := X) P.toBorelTorus Pd.toBorelTorus η S) ∧
      let B := bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      let T := ((Spec (CommRingCat.of (AddMonoidAlgebra k Λ))).asOver (Spec (CommRingCat.of k)))
      (∃ (L : StackLine B) (F : SchemeTorsor T X)
          (χN : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
            (ClassicalPrestack.affineLine k).toBasedCategory)
          (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
          (d : ℤ),
        IsDetLine L ∧ IsRhoTorsor P.toBorelTorus θ F ∧ IsExtensionCharacter P F χN ∧
          IsExponentialCrystal e ∧
          (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := X)
            (F := F)).IsSmoothOfDimension d ∧
          ∃ (V : ModuleCat.{u} k) (_ : Module.Invertible k V),
            Nonempty (StackLine.Iso ((StackLine.constant _ V).tensor (StackLine.constant _ V))
              (StackLine.pullback (X := B) (bunUnipotentToBunGroup P.toBorelTorus X F) L))) ∧
      ∀ L : StackLine B,
        IsDetLine L →
        ∀ (F : SchemeTorsor T X)
          (χN : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
            (ClassicalPrestack.affineLine k).toBasedCategory)
          (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
          (d : ℤ),
          IsRhoTorsor P.toBorelTorus θ F → IsExtensionCharacter P F χN →
          IsExponentialCrystal e →
          (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := X)
            (F := F)).IsSmoothOfDimension d →
          let N := bunUnipotentStack P.toBorelTorus X F
          let p : N.toBasedCategory ⥤ᵇ B.toBasedCategory :=
            bunUnipotentToBunGroup P.toBorelTorus X F
          ∀ (V : ModuleCat.{u} k) [Module.Invertible k V]
            (i : StackLine.Iso ((StackLine.constant N V).tensor (StackLine.constant N V))
              (L.pullback p)),
            let pStar : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh N.deRham :=
              (halfTwisted L).ι ≫
                Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (rootSection p i))
            let expChar := (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χN)).app _ e
            (∃ coeff, IsTwistedCohomology pStar expChar (2 * d) coeff) ∧
            ∀ coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k),
              IsTwistedCohomology pStar expChar (2 * d) coeff →
              ∀ S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}),
                IsSatakeMap (H := H) (X := X) P.toBorelTorus Pd.toBorelTorus η S →
                ∀ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I) (Ψ : I ⟶ Prestack.QCoh LS),
                  IsIndCompletion.{u} j → SSet.PreservesSmallColimits.{u} Ψ →
                  AreEquivalentFunctors (j ≫ Ψ) C.ι →
                  ∃ E : (halfTwisted L : SSet.{u + 1}) ⟶ I,
                    InfinityCat.IsEquivalence E ∧ IsLanglandsFunctor η S coeff (E ≫ Ψ :) := by
  obtain ⟨BG₀, η₀, -, hBG₀, -⟩ := exists_classifyingStack_point k Hd (isEquivalence_toAnimated k)
  obtain ⟨⟨L₀, hL₀⟩, ⟨F₀, hF₀⟩, ⟨e₀, he₀⟩, hvac⟩ :=
    vacuum_coefficient_proved hG P X θ hθ hθω
  have : Algebra.Smooth k Hd := hGd.1
  refine ⟨⟨BG₀, η₀, hBG₀⟩, fun BG η hη => ?_⟩
  have hY := LanglandsSpectral.isArtinStack_localSystems X hGd BG η hη
  refine ⟨exists_indCompletion_supportedCoherent hY
    (LanglandsSpectral.isQuasiSmoothStack_and_atlas_localSystems X hGd BG η hη).1.2.1 _,
    hS BG η hη, ?_, fun L hL => ?_⟩
  · obtain ⟨⟨χ, hχ⟩, ⟨d, hd⟩, ⟨V, hV, -, hi⟩, -⟩ := hvac L₀ F₀ hL₀ hF₀
    exact ⟨L₀, F₀, χ, e₀, d, hL₀, hF₀, hχ, he₀, hd, V, hV, hi⟩
  intro F χ e d hF hχ he hd
  dsimp only
  intro V _ i
  obtain ⟨-, -, -, hcoef⟩ := hvac L F hL hF
  obtain ⟨hex, hall⟩ := hcoef V i χ e d hχ he hd
  refine ⟨hex, fun coeff hc S hS' I j Ψ hj hΨ h => ?_⟩
  obtain ⟨hlin, hcol, hcorep, -⟩ := hall coeff hc
  obtain ⟨I₀, j₀, Ψ₀, E₀, hj₀, hΨ₀, h₀, hE₀, hc₀⟩ :=
    hE BG η hη L hL F χ e d hF hχ he hd V i coeff hc hlin hcol hcorep S hS'
  obtain ⟨U, hU, hU'⟩ := exists_isEquivalence_over_qcoh hY _ hj₀ hj hΨ₀ hΨ h₀ h
  have : SSet.Quasicategory (fibre (spectralFamily.proj X BG) moduleVertex : SSet.{u + 1}) :=
    have := (SpectralFibration.isCoCartesianFibration_spectralFamily X BG).1
    quasicategory_fibre _ _
  refine ⟨E₀ ≫ U, hE₀.comp hU, (hasLanglandsLaws_congr hc₀ ?_).isLanglandsFunctor hG hGd hη hL
    hdual hS' hθ hθω ⟨F, χ, e, d, V, inferInstance, i, hF, hχ, he, hd, hc⟩⟩
  rw [Category.assoc]
  exact hU'.comp_left E₀

end LanglandsTheory

end
