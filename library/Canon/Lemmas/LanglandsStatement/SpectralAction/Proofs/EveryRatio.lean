import Canon.Lemmas.LanglandsStatement.SpectralAction.Proofs.CoarseFunctor

/-!
# The Hecke law of the coarse Langlands functor for every ratio of determinants

Hecke functors on half-twisted crystals are defined with an identification of the ratios of the
determinant line at the two ends of a modification with relative determinants.  The coarse Langlands
functor intertwines the Hecke functors of every such identification with tensor products with the
evaluations, and for every one of them there is such a functor.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.1 and 1.4.

## Main results

* `LanglandsStatement.isLanglandsFunctor_iff_of_isDetRatio`: the laws hold for every ratio.
* `LanglandsStatement.exists_isLanglandsFunctor_of_isDetRatio`: for every ratio there is a functor.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsTheory DerivedGeometry.Prestack SatakeTheory SatakeTheory.CoarseFunctor

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}

/-- **A Langlands functor has the laws for every ratio.** -/
theorem IsLanglandsFunctor.hasLanglandsLawsFor (h : IsLanglandsFunctor η S coeff c)
    {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ) : HasLanglandsLawsFor η S hχ coeff c := by
  obtain ⟨⟨hG, _⟩, ⟨hGd, _⟩, hη, -, ⟨Λ, _, _, _, P, Pd, θ, -, hS, hcoeff⟩, hc⟩ := h
  replace hcoeff := MainEquivalence.isCompactlyCorepresented_of_isVacuumCoefficient hG hcoeff
  obtain ⟨c', -, hc'⟩ := exists_hasLanglandsLawsFor hG hGd hη hS hcoeff hχ
  have : Algebra.Smooth k Hd := hGd.1
  have := (isStableCategory_halfTwisted L).quasicategory
  have := quasicategory_qcoh (localSystems X BG)
  have : Quasicategory (fibre (spectralFamily.proj X BG) moduleVertex : SSet.{u + 1}) :=
    (LanglandsTheory.SpectralFibre.isEquivalence_fromSheaves X BG).2.1
  exact hasLanglandsLawsFor_congr hc'
    (CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv
      (areEquivalentFunctors_of_hasLanglandsLaws hG hGd hη hS hcoeff ⟨χ, hχ, hc'⟩ hc))

variable [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum Hd)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hG : HopfAlgebra.IsReductive k H)
  (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  (θ : CanonicalSquareRoot X.hom) (hcoeff : IsVacuumCoefficient P θ.lineBundle.obj coeff)
  {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ)

include hG hGd hη hdual hS hcoeff

/-- **The Hecke law holds for every ratio of determinants.**  For every identification `χ` of the
ratios of the determinant line with relative determinants a functor `c` is a Langlands functor
exactly when it intertwines the Hecke functors that `χ` defines with tensor products with the
evaluations, and global sections after it are the vacuum coefficient. -/
theorem isLanglandsFunctor_iff_of_isDetRatio :
    IsLanglandsFunctor η S coeff c ↔
      ∃ (Φ : satakeFamily hχ S ⟶ spectralFamily X BG)
        (e : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (satakeFamily.proj hχ S) moduleVertex),
        IntertwinesHecke (spectralFamily.proj X BG) X η (globalAutomorphicFamily.proj χ hχ)
            (globalAutomorphicFamily.keepScalars χ hχ) (spectralFamily.keepColours X BG)
            (spectralFamily.keepScalars X BG) (globalAutomorphicFamily.fromBunSheaves χ hχ)
            (spectralFamily.fromSheaves X BG) Φ e c ∧
          HasSections (pointFamily.proj k) (pointFamily.toLocalSystems X BG)
            (spectralFamily.keepScalars X BG) (satakeFamily.proj hχ S)
            (pullback.fst _ _ ≫ globalAutomorphicFamily.keepScalars χ hχ) Φ e
            (pointFamily.fromComplexes k) coeff :=
  ⟨fun h => h.hasLanglandsLawsFor hχ, fun h => HasLanglandsLaws.isLanglandsFunctor ⟨χ, hχ, h⟩ hG hGd
    hη hχ.isDetLine hdual hS (StatementNotions.isLocallyFreeOfRank_one θ.lineBundle.property) ⟨θ.iso⟩
      hcoeff⟩

/-- **For every ratio of determinants there is a Langlands functor** that intertwines the Hecke
functors defined with it with tensor products with the evaluations.  A determinant line has such a
ratio: `LanglandsTheory.exists_isDetRatio`. -/
theorem exists_isLanglandsFunctor_of_isDetRatio :
    ∃ c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG),
      SSet.PreservesSmallColimits.{u} c ∧ IsLanglandsFunctor η S coeff c ∧
        ∃ (Φ : satakeFamily hχ S ⟶ spectralFamily X BG)
          (e : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (satakeFamily.proj hχ S) moduleVertex),
          IntertwinesHecke (spectralFamily.proj X BG) X η (globalAutomorphicFamily.proj χ hχ)
              (globalAutomorphicFamily.keepScalars χ hχ) (spectralFamily.keepColours X BG)
              (spectralFamily.keepScalars X BG) (globalAutomorphicFamily.fromBunSheaves χ hχ)
              (spectralFamily.fromSheaves X BG) Φ e c ∧
            HasSections (pointFamily.proj k) (pointFamily.toLocalSystems X BG)
              (spectralFamily.keepScalars X BG) (satakeFamily.proj hχ S)
              (pullback.fst _ _ ≫ globalAutomorphicFamily.keepScalars χ hχ) Φ e
              (pointFamily.fromComplexes k) coeff := by
  obtain ⟨c, hc, h⟩ := exists_hasLanglandsLawsFor hG hGd hη hS
    (SatakeTheory.MainEquivalence.isCompactlyCorepresented_of_isVacuumCoefficient hG hcoeff) hχ
  exact ⟨c, hc,
    (isLanglandsFunctor_iff_of_isDetRatio hG hGd hη hdual hS θ hcoeff hχ).2 h, h⟩

end LanglandsStatement

end
