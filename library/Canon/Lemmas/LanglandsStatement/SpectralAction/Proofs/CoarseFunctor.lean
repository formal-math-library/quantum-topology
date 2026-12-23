import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.LeftAdjoint
import Canon.Lemmas.LanglandsTheory.Main.Proofs.Assembly
import Canon.Lemmas.LanglandsStatement.LanglandsFunctorLaws
import Canon.Lemmas.LanglandsStatement.SpectralAction.Proofs.LanglandsLeftAdjoints
import Canon.Lemmas.LanglandsStatement.SpectralAction.Proofs.PoincareObject
import Canon.Lemmas.LanglandsStatement.SpectralAction.Proofs.RanSheaves
import Canon.Lemmas.LanglandsStatement.SpectralAction.RightAdjoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.Exists

/-!
# The coarse Langlands functor is right adjoint to the spectral action

Sheaves on the local systems of the dual group act on half-twisted crystals on the stack of bundles.
A functor is a Langlands functor exactly when it is right adjoint to the functor `E ↦ E ⋆ A`, for
the vacuum Poincaré object `A`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `LanglandsStatement.isLanglandsFunctor_iff_isLeftAdjoint`: the comparison.
* `LanglandsStatement.IsLanglandsFunctor.areNaturallyEquivalent`: the functor is unique.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial CartesianMonoidalCategory InfinityCat
  DerivedGeometry ClassicalLanglands LanglandsSpectral LanglandsTheory DerivedGeometry.Prestack
  SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [Algebra.FiniteType k Hd] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c c' : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}

/-- **The coarse Langlands functor is right adjoint to the spectral action** on the vacuum Poincaré
object: a functor `c` is a Langlands functor exactly when it is right adjoint to the functor
`E ↦ E ⋆ A` from sheaves on the local systems, for the vacuum Poincaré object `A`. -/
theorem isLanglandsFunctor_iff_isLeftAdjoint [ConnectedSpace (PrimeSpectrum H)]
    [ConnectedSpace (PrimeSpectrum Hd)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
    (hη : IsClassifyingStack k Hd η) {P : HopfAlgebra.Pinning k H Λ}
    {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) (hL : IsDetLine L)
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) (θ : CanonicalSquareRoot X.hom)
    (hcoeff : IsVacuumCoefficient P θ.lineBundle.obj coeff)
    {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌} (hA : IsPoincareObject P θ.lineBundle.obj A) :
    IsLanglandsFunctor η S coeff c ↔ ∃ F, IsSpectralAction S A F ∧ IsLeftAdjoint F c := by
  replace hA := (isCorepresentedBy_iff_isPoincareObject hG hcoeff).2 hA
  have hc := SatakeTheory.MainEquivalence.isCompactlyCorepresented_of_isVacuumCoefficient hG hcoeff
  have hQ (Y : Prestack k) := quasicategory_qcoh Y
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨O, hO⟩ := exists_sheafClass_eq (1 : SheafClasses (localSystems X BG))
    obtain ⟨μO, μA, h₁, h₂, ⟨Loc, hLoc⟩, h₃, -⟩ := exists_ranSheaves hG hGd hη hL hS hO A
    obtain ⟨χ, hχ⟩ := exists_isDetRatio.{u, u + 1} hG hL
    obtain ⟨i, hi⟩ := exists_lift_of_isIso_fibreMap rfl
      (isIso_fibreMap_moduleVertex (hχ := hχ) hS.1.choose)
      (globalAutomorphicFamily.fromBunSheaves χ hχ)
    obtain ⟨F, hF⟩ := exists_isLeftAdjoint_of_hasLanglandsLaws hG hGd hη hS hc h.hasLanglandsLaws
    exact ⟨F, ⟨FoundationalLemmas.SigmaInfinity.preservesSmallColimits_of_isLeftAdjoint hF, χ, hχ, i,
      O, Loc, hi, hO, (h₁ _).2 hLoc,
      (h₂ hχ hi _).2 ((hLoc.comp_iff hF).2 (h₃ hA hc h.hasLanglandsLaws))⟩, hF⟩
  · rintro ⟨F, ⟨-, χ, hχ, i, O, Loc, hi, hO, h, h'⟩, hF⟩
    obtain ⟨μO, μA, h₁, h₂, -, h₃, h₄⟩ := exists_ranSheaves hG hGd hη hL hS hO A
    obtain ⟨c₀, -, hc₀⟩ := exists_hasLanglandsLaws hG hGd hη hL hS hc
    have e := ((((h₁ _).1 h).comp_iff hF).1 ((h₂ hχ hi _).1 h')).symm
    have e' := h₄ ((h₃ hA hc hc₀).trans e)
    have : Quasicategory (fibre (spectralFamily.proj X BG) moduleVertex : SSet.{u + 1}) :=
      (LanglandsTheory.SpectralFibre.isEquivalence_fromSheaves X BG).2.1
    exact (hasLanglandsLaws_congr hc₀ e').isLanglandsFunctor hG hGd hη hL hdual hS
      (StatementNotions.isLocallyFreeOfRank_one θ.lineBundle.property) ⟨θ.iso⟩ hcoeff

/-- **The coarse Langlands functor is unique** up to natural equivalence. -/
theorem IsLanglandsFunctor.areNaturallyEquivalent (h : IsLanglandsFunctor η S coeff c)
    (h' : IsLanglandsFunctor η S coeff c') : AreNaturallyEquivalent c c' := by
  obtain ⟨⟨hG, _⟩, ⟨hGd, _⟩, hη, -, ⟨Λ, _, _, _, P, Pd, θ, -, hS, hcoeff⟩, hc⟩ := h
  have := (isStableCategory_halfTwisted L).quasicategory
  have := quasicategory_qcoh (localSystems X BG)
  exact CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv
    (areEquivalentFunctors_of_hasLanglandsLaws hG hGd hη hS
      (SatakeTheory.MainEquivalence.isCompactlyCorepresented_of_isVacuumCoefficient hG hcoeff) hc
      h'.hasLanglandsLaws)

end LanglandsStatement

end
