import Canon.Lemmas.LanglandsTheory.Hecke.Unit.ColouredDetection
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.NoPositions
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.SatakeFamily

/-!
# Detection for the sources of a map of colours

Over a tuple without colours a map of colours is an isomorphism of fibres, so if colours and the
value along an operation into a module alone identify a fibre of the automorphic family with a
product, colours and that value detect the objects of the family over the sources and every pair
lifts.

## Main results

* `LanglandsTheory.identifiesFibre_satakeFamily`
* `LanglandsTheory.isUnitalAt_satakeFamily_of_identifiesFibre`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry LanglandsStatement
  LanglandsStatement.HeckeActionOperad ClassicalLanglands LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  (hχ : IsDetRatio χ) {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)

/-- Over a tuple without colours a map of colours is an isomorphism. -/
theorem isIso_fibreMap_of_isEmpty_colours (hS₀ : S ≫ automorphicFamily.proj k H X =
    representationFamily.proj X BG) {T : FactorisationOperad.{u + 1}}
    (hT : (FactorisationOperad.toFinPtd.obj T).card = 0) :
    IsIso (fibreMap (p := representationFamily.proj X BG) (q := automorphicFamily.proj k H X)
      S hS₀ (nerveEquiv.symm T)) := by
  have key : ∀ d, Subsingleton ((fibre (automorphicFamily.proj k H X) (nerveEquiv.symm T) :
      SSet.{u + 1}).obj d) := fun d => by
    refine ⟨fun ⟨⟨x, hx⟩, ha⟩ ⟨⟨y, hy⟩, hb⟩ => ?_⟩
    obtain rfl : x = y := congrArg Subtype.val
      ((subsingleton_fibre_correspondenceFamily _ _ _ hT d).elim ⟨x, ha⟩ ⟨y, hb⟩)
    rfl
  refine (NatTrans.isIso_iff_isIso_app _).2 fun d => (isIso_iff_bijective _).2 ⟨fun a b _ => ?_,
    fun b => ?_⟩
  · exact (subsingleton_fibre_correspondenceFamily _ _ _ hT d).elim a b
  · obtain ⟨a⟩ := nonempty_fibre_correspondenceFamily _ _ _ hT d
    exact ⟨a, (key d).elim _ _⟩

variable (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hS hG hL hA

/-- Along an operation into a module alone, colours and value identify a fibre over the
sources with a product when they do so in the automorphic family. -/
theorem identifiesFibre_satakeFamily {Y : HeckeActionOperad.{u + 1}} {t : ℕ}
    {f : Y ⟶ moduleObject t}
    (h : IdentifiesFibre (globalAutomorphicFamily.keepColours_proj χ hχ) f) :
    IdentifiesFibre (satakeFamily_colours_proj hχ hS) f := by
  obtain ⟨F, hF, h⟩ := h
  have := innerFibration_keepColours_of_leftFibrations χ hχ hG hL
  obtain ⟨G, hG'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration
    (isCoCartesianFibration_satakeFamily hχ hS hG hL hA) (nerve.edgeMk f)
  have : IsIso (fibreMap (p := representationFamily.proj X BG)
      (q := automorphicFamily.proj k H X) S hS.choose
      ((nerveMap algebraPart).app (Opposite.op ⦋0⦌)
        (nerveEquiv.symm (moduleObject.{u + 1} t)))) := by
    rw [show (nerveMap algebraPart).app (Opposite.op ⦋0⦌)
        (nerveEquiv.symm (moduleObject.{u + 1} t)) =
      nerveEquiv.symm (moduleObject.{u + 1} t).points from ComposableArrows.ext₀ rfl]
    exact isIso_fibreMap_of_isEmpty_colours hS.choose rfl
  exact ⟨G, hG', isEquivalence_lift_colourMap_colourPullback
    (globalAutomorphicFamily.keepColours_proj χ hχ) hS.choose hA
    (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA)
    (isCoCartesianFibration_representationFamily X BG)
    (isLocallyCoCartesianEdge_keepColours χ hχ) (isLocallyCoCartesianEdge_map_representation hS)
    (isIsofibration_fibreMap_keepColours_of_leftFibrations χ hχ hG hL) hF h hG'⟩

/-- **The unit clause of the sources from the fibres of the automorphic family**: colours and
forgetting need only identify three kinds of fibres of the automorphic family with products. -/
theorem isUnitalAt_satakeFamily_of_identifiesFibre
    {U : ℕ → (representationFamily X BG) _⦋0⦌ → Prop}
    (hU : ∀ n v, U n v →
      ∃ v' : (colourFibre (representationFamily.proj X BG) (heckeObject n)) _⦋0⦌, v'.1 = v ∧
        AreNaturallyEquivalent (SSet.const v' : Δ[0] ⟶ _)
          (SSet.const (sectionColour (unitRepresentations X BG) (unitRepresentations_proj X BG)
            (heckeObject n))))
    (hhecke : ∀ n, IdentifiesFibre (globalAutomorphicFamily.keepColours_proj χ hχ)
      (forgetHecke.{u + 1} n))
    (hlater : ∀ n, IdentifiesFibre (globalAutomorphicFamily.keepColours_proj χ hχ)
      (forgetLater.{u + 1} 0 n))
    (hpair : ∀ n, IdentifiesFibre (globalAutomorphicFamily.keepColours_proj χ hχ)
      (forgetFirst 0 n ≫ forgetHecke.{u + 1} n))
    (hone : ActsAsProjection (satakeFamily_colours_proj hχ hS) 0
      (sectionColour (unitRepresentations X BG) (unitRepresentations_proj X BG) (heckeObject 0))) :
    IsUnitalAt (satakeFamily.proj hχ S)
      (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) U :=
  have hq := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hqR := (isCoCartesianFibration_representationFamily X BG).1
  isUnitalAt_satakeFamily_of_oneLabel hχ hS hG hL hA hU
    (fun n => (identifiesFibre_satakeFamily hχ hS hG hL hA (hhecke n)).detectsBy hq hqR)
    (fun n => (identifiesFibre_satakeFamily hχ hS hG hL hA (hlater n)).detectsBy hq hqR)
    (fun n => (identifiesFibre_satakeFamily hχ hS hG hL hA (hpair n)).liftsAlong hq hqR) hone

end LanglandsTheory

end
