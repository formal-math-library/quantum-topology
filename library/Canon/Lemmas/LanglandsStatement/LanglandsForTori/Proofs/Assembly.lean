import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.ClassicalLanglands.BunDeformation
import Canon.ClassicalLanglands.Curve
import Canon.ClassicalLanglands.Curve.CanonicalBundle
import Canon.DerivedGeometry.CoherentSheaves
import Canon.InfinityCat.CompactlyGenerated
import Canon.InfinityCat.EquivalentFunctors
import Canon.InfinityCat.IndCompletionPredicate
import Canon.InfinityCat.TStructure
import Canon.LanglandsStatement.DetLine
import Canon.LanglandsStatement.ExponentialCrystal
import Canon.LanglandsStatement.ExtensionCharacter
import Canon.LanglandsStatement.LanglandsFunctor
import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.LanglandsStatement.RhoTorsor
import Canon.LanglandsStatement.RootSection
import Canon.LanglandsStatement.VacuumCoefficient.Proofs
import Canon.Lemmas.LanglandsStatement.LanglandsForTori.Proofs.IndCompletionClauses
import Canon.RingTheory.HopfAlgebra.Radical
import Canon.Lemmas.LanglandsStatement.LanglandsLaws

/-!
# Langlands for tori from the geometry of local systems and the equivalence

The classifying stack, the colimit-preserving extensions of the inclusion of the coherent sheaves
with nilpotent support and the data of the vacuum coefficient are supplied, so the statement
follows from the geometry of the stack of local systems and, for a coefficient that is pullback to
the trivial bundle, an equivalence that is a Langlands functor over it.

## Main results

* `LanglandsStatement.langlandsForTori_of_geometry`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  ClassicalLanglands HopfAlgebra DerivedGeometry InfinityCat

namespace LanglandsStatement

/-- **Langlands for tori**, from a quasi-smooth stack of local systems with the sections clause
and, for every coefficient given by pullback to the trivial bundle, an equivalence over it that
intertwines Hecke functors with evaluations. -/
theorem langlandsForTori_of_geometry (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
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
    (hT : Function.Injective P.torus)
    (hLS : ∀ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj),
      IsClassifyingStack k Hd η → Prestack.IsQuasiSmoothStack (localSystems X BG) ∧
        HasAffineDiagonal (localSystems X BG).proj)
    (hsec : ∀ BG : Prestack k, Prestack.IsQuasiSmoothStack (localSystems X BG) →
      ∀ N : Prestack.SupportCondition (localSystems X BG),
        Prestack.IsConicalSupportCondition (localSystems X BG) N →
      ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (Prestack.smoothPoints (localSystems X BG) : SSet.{u + 1}))
        (i : (Prestack.supportedModules (localSystems X BG) N : SSet.{u + 1}) ⟶ Z),
        IsFibrewiseIndCompletion.{u} (Prestack.supportedModulesProj (localSystems X BG) N) q i →
        ∃ Θ : (Prestack.supportedCoherent (localSystems X BG) N : SSet.{u + 1}) ⟶
            (coCartesianSections q (fst (Prestack.smoothPoints (localSystems X BG) : SSet.{u + 1})
              Δ[0]) : SSet.{u + 1}),
          Θ ≫ (coCartesianSections q (fst (Prestack.smoothPoints (localSystems X BG) :
              SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
              MonoidalClosed.curry (Prestack.supportedRestriction (localSystems X BG) N ≫ i) ∧
            IsIndCompletion.{u} Θ)
    (hequiv : ∀ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj),
      IsClassifyingStack k Hd η →
      let LS := localSystems X BG
      let B := bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      let T := ((Spec (CommRingCat.of (AddMonoidAlgebra k Λ))).asOver (Spec (CommRingCat.of k)))
      ∀ L : StackLine B,
        IsDetLine L →
        ∀ (F : SchemeTorsor T X),
          IsRhoTorsor P.toBorelTorus θ F →
          let N := bunUnipotentStack P.toBorelTorus X F
          let p : N.toBasedCategory ⥤ᵇ B.toBasedCategory :=
            bunUnipotentToBunGroup P.toBorelTorus X F
          ∀ (V : ModuleCat.{u} k) [Module.Invertible k V]
            (i : StackLine.Iso ((StackLine.constant N V).tensor (StackLine.constant N V))
              (L.pullback p)),
            let pStar : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh N.deRham :=
              (halfTwisted L).ι ≫
                Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (rootSection p i))
            ∀ coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k),
              IsPullbackToPoint pStar coeff →
              ∀ S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}),
                IsSatakeMap (H := H) (X := X) P.toBorelTorus Pd.toBorelTorus η S →
                ∃ c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh LS,
                  InfinityCat.IsEquivalence c ∧ HasLanglandsLaws η S coeff c) :
    (∃ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η) ∧
    ∀ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η →
      let LS := localSystems X BG
      let C := Prestack.supportedCoherent LS (nilpotentSupport X Hd η)
      (∃ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I) (Ψ : I ⟶ Prestack.QCoh LS),
        IsIndCompletion.{u} j ∧ SSet.PreservesSmallColimits.{u} Ψ ∧
          AreEquivalentFunctors (j ≫ Ψ) C.ι) ∧
      (∀ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I) (Ψ : I ⟶ Prestack.QCoh LS),
        IsIndCompletion.{u} j → SSet.PreservesSmallColimits.{u} Ψ →
          AreEquivalentFunctors (j ≫ Ψ) C.ι → InfinityCat.IsEquivalence Ψ) ∧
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
                ∃ c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh LS,
                  InfinityCat.IsEquivalence c ∧ HasLanglandsLaws η S coeff c := by
  obtain ⟨hBG, hΨ⟩ :=
    langlandsForTori_indCompletion_of_geometry k X H P Hd hGd Pd hdual hT hLS hsec
  obtain ⟨⟨L₀, hL₀⟩, ⟨F₀, hF₀⟩, ⟨e₀, he₀⟩, hvac⟩ :=
    vacuum_coefficient_proved hG P X θ hθ hθω
  refine ⟨hBG, fun BG η hη => ⟨(hΨ BG η hη).1, (hΨ BG η hη).2, ?_, ?_⟩⟩
  · obtain ⟨⟨χ, hχ⟩, ⟨d, hd⟩, ⟨V, hV, -, hi⟩, -⟩ := hvac L₀ F₀ hL₀ hF₀
    exact ⟨L₀, F₀, χ, e₀, d, hL₀, hF₀, hχ, he₀, hd, V, hV, hi⟩
  · intro L hL F χ e d hF hχ he hd
    dsimp only
    intro V _ i
    obtain ⟨-, -, -, hcoef⟩ := hvac L F hL hF
    obtain ⟨hex, hall⟩ := hcoef V i χ e d hχ he hd
    exact ⟨hex, fun coeff hc =>
      hequiv BG η hη L hL F hF V i coeff ((hall coeff hc).2.2.2 hT).2.2⟩

end LanglandsStatement

end
