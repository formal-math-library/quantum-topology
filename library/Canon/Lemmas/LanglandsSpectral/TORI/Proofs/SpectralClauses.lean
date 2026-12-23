import Canon.LanglandsStatement.VacuumCoefficient.Proofs
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.ParabolicClause
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocalSystemsPerfectReductive
import Canon.Lemmas.LanglandsSpectral.TORI.Proofs.IndCompletionClause

/-!
# The clauses of Langlands for tori that ask for no functor

Local systems of a connected reductive group form a quasi-smooth perfect Artin stack, so for a
torus the ind-coherent sheaves with nilpotent support are the quasi-coherent sheaves; the data of
the vacuum coefficient exist, and the coefficient is pullback to the trivial bundle.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `LanglandsSpectral.langlandsForTori_spectral`: the classifying stack and the two spectral
  clauses.
* `LanglandsSpectral.langlandsForTori_vacuum`: the data of the vacuum coefficient and the
  coefficient.
-/

noncomputable section

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  AlgebraicGeometry DerivedGeometry LanglandsStatement ClassicalLanglands HopfAlgebra

namespace LanglandsSpectral

/-- **Langlands for tori, the spectral side**: a classifying stack of the dual torus exists, and
for each of them an Ind-completion of the coherent sheaves with nilpotent support with its functor
to quasi-coherent sheaves exists, and every such functor is an equivalence. -/
theorem langlandsForTori_spectral (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (H : Type u) [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (P : HopfAlgebra.Pinning k H Λ) (Hd : Type u) [CommRing Hd]
    [HopfAlgebra k Hd] (hGd : HopfAlgebra.IsReductive k Hd) [ConnectedSpace (PrimeSpectrum Hd)]
    (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)) (hdual : P.IsDual Pd)
    (hT : Function.Injective P.torus) :
    (∃ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η) ∧
    ∀ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η →
      let LS := localSystems X BG
      let C := Prestack.supportedCoherent LS (nilpotentSupport X Hd η)
      (∃ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I) (Ψ : I ⟶ Prestack.QCoh LS),
        IsIndCompletion.{u} j ∧ SSet.PreservesSmallColimits.{u} Ψ ∧
          AreEquivalentFunctors (j ≫ Ψ) C.ι) ∧
      ∀ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I) (Ψ : I ⟶ Prestack.QCoh LS),
        IsIndCompletion.{u} j → SSet.PreservesSmallColimits.{u} Ψ →
          AreEquivalentFunctors (j ≫ Ψ) C.ι → InfinityCat.IsEquivalence Ψ := by
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨BG₀, η₀, -, hBG₀, -⟩ := exists_classifyingStack_point k Hd (isEquivalence_toAnimated k)
  exact ⟨⟨BG₀, η₀, hBG₀⟩, fun BG η hη => langlandsForTori_indCompletion_of_perfect k X H P Hd hGd
    Pd hdual hT hη (isQuasiSmoothStack_and_atlas_localSystems X hGd BG η hη).1
    (isPerfectArtinStack_localSystems hGd hη)⟩

/-- **Langlands for tori, the vacuum coefficient**: the data exist, and for all data the
coefficient exists and is pullback to the trivial bundle. -/
theorem langlandsForTori_vacuum (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (θ : X.left.Modules) (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hG : HopfAlgebra.IsReductive k H) [ConnectedSpace (PrimeSpectrum H)]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (P : HopfAlgebra.Pinning k H Λ) (hT : Function.Injective P.torus) :
    (∃ (L : StackLine (bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
        (F : SchemeTorsor ((Spec (CommRingCat.of (AddMonoidAlgebra k Λ))).asOver
          (Spec (CommRingCat.of k))) X)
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
            (StackLine.pullback
              (X := (bunStack X
                ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
              (bunUnipotentToBunGroup P.toBorelTorus X F) L))) ∧
    ∀ L : StackLine (bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))),
      IsDetLine L →
      ∀ (F : SchemeTorsor ((Spec (CommRingCat.of (AddMonoidAlgebra k Λ))).asOver
          (Spec (CommRingCat.of k))) X)
        (χN : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
          (ClassicalPrestack.affineLine k).toBasedCategory)
        (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
        (d : ℤ),
        IsRhoTorsor P.toBorelTorus θ F → IsExtensionCharacter P F χN →
        IsExponentialCrystal e →
        (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := X)
          (F := F)).IsSmoothOfDimension d →
        let N := bunUnipotentStack P.toBorelTorus X F
        let p : N.toBasedCategory ⥤ᵇ
            (bunStack X
              ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).toBasedCategory :=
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
            IsTwistedCohomology pStar expChar (2 * d) coeff → IsPullbackToPoint pStar coeff := by
  obtain ⟨⟨L₀, hL₀⟩, ⟨F₀, hF₀⟩, ⟨e₀, he₀⟩, hvac⟩ :=
    vacuum_coefficient_proved hG P X θ hθ hθω
  refine ⟨?_, fun L hL F χ e d hF hχ he hd => ?_⟩
  · obtain ⟨⟨χ, hχ⟩, ⟨d, hd⟩, ⟨V, hV, -, hi⟩, -⟩ := hvac L₀ F₀ hL₀ hF₀
    exact ⟨L₀, F₀, χ, e₀, d, hL₀, hF₀, hχ, he₀, hd, V, hV, hi⟩
  · dsimp only
    intro V _ i
    obtain ⟨-, -, -, hcoef⟩ := hvac L F hL hF
    obtain ⟨hex, hall⟩ := hcoef V i χ e d hχ he hd
    exact ⟨hex, fun coeff hc => ((hall coeff hc).2.2.2 hT).2.2⟩

end LanglandsSpectral

end
