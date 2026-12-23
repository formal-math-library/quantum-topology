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
import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.LanglandsStatement.RhoTorsor
import Canon.LanglandsStatement.RootSection
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.SpectralSide
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.VacuumTorus
import Canon.Lemmas.LanglandsStatement.LanglandsLaws
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# Langlands for tori from the equivalence

The spectral clauses, the data of the vacuum coefficient and, a torus having a point as
`Bun_{N,ρ(ω)}`, the coefficient itself are supplied, so Langlands for a torus
follows from an equivalence that intertwines Hecke functors with evaluations, for a coefficient
that is pullback to the trivial bundle.

## Main results

* `LanglandsTheory.langlandsForTori_of_equivalence`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  ClassicalLanglands HopfAlgebra DerivedGeometry InfinityCat

namespace LanglandsTheory

open LanglandsStatement

/-- **Langlands for tori**, from, for every coefficient given by pullback to the trivial bundle,
an equivalence over it that intertwines Hecke functors with evaluations. -/
theorem langlandsForTori_of_equivalence (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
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
    langlandsForTori_spectralSide k X H P Hd hGd Pd hdual hT
  refine ⟨hBG, fun BG η hη => ⟨(hΨ BG η hη).1, (hΨ BG η hη).2,
    langlandsForTori_vacuumData hθ P hθω hG hT, ?_⟩⟩
  intro L hL F χ e d hF hχ he hd
  dsimp only
  intro V _ i
  obtain ⟨hex, hall⟩ := langlandsForTori_coefficient P hT
    ((halfTwisted L).ι ≫ Prestack.underlyingPullback (ClassicalPrestack.deRhamMap
      (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i))) χ he hd
  exact ⟨hex, fun coeff hc => hequiv BG η hη L hL F hF V i coeff (hall coeff hc)⟩

end LanglandsTheory

end
