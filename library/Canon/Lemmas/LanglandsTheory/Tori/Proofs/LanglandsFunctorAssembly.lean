import Canon.Lemmas.LanglandsTheory.Sections.ModuleFibre
import Canon.Lemmas.LanglandsTheory.Tori.FamilyAssembly
import Canon.Lemmas.LanglandsTheory.Tori.ScalarsIsofibration
import Canon.Lemmas.InfinityCat.LocallyCoCartesianSections
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration
import Canon.Lemmas.LanglandsStatement.LanglandsLaws

/-!
# A Langlands functor from a transform of families

A map from the spectral family to the family over the sources of a Satake map that is an
equivalence on each fibre, is strict on scalars and keeps colours up to equivalence has an inverse
that underlies a Langlands functor, as soon as global sections on the spectral side are the
coefficient.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4 and 1.5.

## Main results

* `LanglandsTheory.exists_hasLanglandsLaws_of_transform`: the functor.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- The colours of the family over the sources of a map over the operators lie over forgetting
the module and the scalars. -/
theorem satakeFamily_snd_proj
    (hS : S ≫ automorphicFamily.proj k H X = representationFamily.proj X BG) :
    pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S ≫ representationFamily.proj X BG =
      satakeFamily.proj hχ S ≫ nerveMap HeckeActionOperad.algebraPart :=
  (pullback.snd _ S ≫= hS.symm).trans ((Category.assoc _ _ _).symm.trans
    ((pullback.condition.symm =≫ _).trans ((Category.assoc _ _ _).trans
      ((pullback.fst _ S ≫= globalAutomorphicFamily.keepColours_proj χ hχ).trans
        (Category.assoc _ _ _).symm))))

variable {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  {d : (Prestack.QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ (halfTwisted L : SSet.{u + 1})}
  {Ψ : spectralFamily X BG ⟶ satakeFamily hχ S}
  {e : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (satakeFamily.proj hχ S) moduleVertex}

/-- **A Langlands functor from a transform of families**: the inverse of a fibrewise equivalence
from the spectral family that is `d` over the module alone is a Langlands functor for `coeff` when
global sections are `d` followed by `coeff`. -/
theorem exists_hasLanglandsLaws_of_transform
    (hS : S ≫ automorphicFamily.proj k H X = representationFamily.proj X BG)
    (hA : IsCoCartesianFibration (satakeFamily.proj hχ S))
    (hU : IsUnitalAt (satakeFamily.proj hχ S)
      (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
    (he : e ≫ (fibre (satakeFamily.proj hχ S) moduleVertex).ι ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫
        (fibre (globalAutomorphicFamily.proj χ hχ) moduleVertex).ι)
    (hq : Ψ ≫ satakeFamily.proj hχ S = spectralFamily.proj X BG)
    (hΨc : PreservesLocallyCoCartesianEdges (spectralFamily.proj X BG)
      (satakeFamily.proj hχ S) Ψ)
    (hΨ : ∀ s, InfinityCat.IsEquivalence (fibreMap Ψ hq s))
    (hsc : Ψ ≫ pullback.fst _ S ≫ globalAutomorphicFamily.keepScalars χ hχ =
      spectralFamily.keepScalars X BG)
    (hcol : AreNaturallyEquivalentOver (representationFamily.proj X BG)
      (Ψ ≫ pullback.snd _ S) (spectralFamily.keepColours X BG))
    (hd : InfinityCat.IsEquivalence d)
    (hde : AreNaturallyEquivalent
      (spectralFamily.fromSheaves X BG ≫ fibreMap Ψ hq moduleVertex) (d ≫ e))
    (hfib : Sections.HasFibreRightAdjoints X BG) (hbase : Sections.HasSectionsBaseChange X BG)
    (heP : InfinityCat.IsEquivalence (pointFamily.fromComplexes k))
    (heB : InfinityCat.IsEquivalence (spectralFamily.fromSheaves X BG))
    {sections : (⟨Prestack.QCoh (localSystems X BG), heB.1⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨Prestack.QCoh (Prestack.point k), heP.1⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk
      (Prestack.underlyingPullback (Prestack.toPoint (localSystems X BG)))) sections)
    (hcoeff : AreNaturallyEquivalent (d ≫ coeff) sections.hom) :
    ∃ c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG),
      InfinityCat.IsEquivalence c ∧ HasLanglandsLaws η S coeff c := by
  have hrep := isCoCartesianFibration_representationFamily X BG
  have := hrep.1
  have := quasicategory_of_innerFibration (representationFamily.proj X BG)
  have : Quasicategory (fibre (pointFamily.proj k) moduleVertex : SSet.{u + 1}) := heP.2.1
  have : Quasicategory (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) := heP.1
  have := heB.2.1
  obtain ⟨R, hR, hRe, hRs, hadj⟩ := Sections.exists_sections hfib hbase
  have sq : AreNaturallyEquivalent
      (Prestack.underlyingPullback (Prestack.toPoint (localSystems X BG)) ≫
        spectralFamily.fromSheaves X BG)
      (pointFamily.fromComplexes k ≫ fibreMap (pointFamily.toLocalSystems X BG)
        (pointFamily.toLocalSystems_proj X BG) moduleVertex) := by
    rw [← fromComplexes_toLocalSystems]
    exact areNaturallyEquivalent_refl _
  have hR' := (Sections.areNaturallyEquivalent_moduleFibre (pointFamily.toLocalSystems_proj X BG)
    R hR hRe hadj heP heB adj sq).trans (hcoeff.symm.comp_right (pointFamily.fromComplexes k))
  rw [Category.assoc] at hR'
  have hsA : (pullback.fst _ S ≫ globalAutomorphicFamily.keepScalars χ hχ) ≫ scalarFamily.proj k =
      satakeFamily.proj hχ S ≫ nerveMap HeckeActionOperad.scalarPart := by
    refine (Category.assoc _ _ _).trans ((pullback.fst _ S ≫= ?_).trans (Category.assoc _ _ _).symm)
    exact (Category.assoc _ _ _).trans
      (((globalAutomorphicFamily χ hχ).ι ≫= correspondenceFamily.keep_proj _ _ _ _ _).trans
        (Category.assoc _ _ _).symm)
  obtain ⟨c, Φ, h, hc, hcol', hsc', hΦ, hsec⟩ := exists_familyMap_with_sections hA
    (SpectralFibration.isCoCartesianFibration_spectralFamily X BG) hsA
    (isIsofibration_keepScalars X BG) hq hΨc hΨ hsc (satakeFamily_snd_proj hS) hcol hd hde
    R hR hRe hRs hadj hR'
  have hv : HasActionValues (satakeFamily.proj hχ S) := fun x f _ _ hf _ => by
    obtain ⟨e', h₁, h₂, h₃⟩ := hA.2 x f hf
    exact ⟨e', h₁, h₂, (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hA e').1 h₃⟩
  exact ⟨c, hc, χ, hχ, Φ, e, ⟨h, hcol', hsc', hv, hU, he, hΦ⟩, hsec⟩

end LanglandsTheory

end
