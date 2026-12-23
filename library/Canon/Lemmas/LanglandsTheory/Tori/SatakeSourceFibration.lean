import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.LanglandsTheory.Family.KeepColoursCoCartesian
import Canon.Lemmas.LanglandsTheory.Family.LocalFromGlobal
import Canon.Lemmas.LanglandsSpectral.HK.ColouredFibration
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursLeft
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration

/-!
# The family over the sources of a map of colours is a coCartesian fibration

Let `S` be a map from representations to half-twisted crystals on the local Hecke spaces that
carries values to values.  If the automorphic family is a coCartesian fibration and chains with
roots are cofibred in groupoids, the automorphic family with representations as colours is a
coCartesian fibration over the operators of Hecke actions, and an edge of it is coCartesian as soon
as both its components are.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.

## Main results

* `LanglandsTheory.isCoCartesianFibration_satakeFamily`: the fibration, for any `S` that keeps
  values.
* `LanglandsTheory.isCoCartesianEdge_satakeFamily`: its coCartesian edges from their components.
* `LanglandsTheory.isLocallyCoCartesianEdge_satakeFamily_colour`: the colours of coCartesian edges.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial InfinityCat DerivedGeometry
  LanglandsStatement ClassicalLanglands LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  (hχ : IsDetRatio χ) {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hS in
/-- A map that keeps values sends coCartesian edges of representations to locally coCartesian
edges. -/
theorem isLocallyCoCartesianEdge_map_representation
    (e : (representationFamily X BG) _⦋1⦌)
    (he : IsCoCartesianEdge (representationFamily.proj X BG) e) :
    IsLocallyCoCartesianEdge (automorphicFamily.proj k H X) (S.app _ e) :=
  hS.choose_spec.1 e ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge
    (isCoCartesianFibration_representationFamily X BG) e).1 he)

include hS hG hL hA

/-- **The family over the sources of `S` is a coCartesian fibration** over the operators of Hecke
actions. -/
theorem isCoCartesianFibration_satakeFamily :
    IsCoCartesianFibration (satakeFamily.proj hχ S) :=
  have := innerFibration_keepColours_of_leftFibrations χ hχ hG hL
  isCoCartesianFibration_colourPullback (globalAutomorphicFamily.keepColours_proj χ hχ) hS.choose
    hA (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA)
    (isCoCartesianFibration_representationFamily X BG)
    (isLocallyCoCartesianEdge_keepColours χ hχ) (isLocallyCoCartesianEdge_map_representation hS)
    (isIsofibration_fibreMap_keepColours_of_leftFibrations χ hχ hG hL)

/-- The colours of a coCartesian edge of the family over the sources form a locally coCartesian
edge of representations. -/
theorem isLocallyCoCartesianEdge_satakeFamily_colour (e : (satakeFamily hχ S) _⦋1⦌)
    (he : IsCoCartesianEdge (satakeFamily.proj hχ S) e) :
    IsLocallyCoCartesianEdge (representationFamily.proj X BG) ((pullback.snd _ S).app _ e) :=
  have := innerFibration_keepColours_of_leftFibrations χ hχ hG hL
  isLocallyCoCartesianEdge_colour (globalAutomorphicFamily.keepColours_proj χ hχ) hS.choose
    hA (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA)
    (isCoCartesianFibration_representationFamily X BG)
    (isLocallyCoCartesianEdge_keepColours χ hχ) (isLocallyCoCartesianEdge_map_representation hS)
    (isIsofibration_fibreMap_keepColours_of_leftFibrations χ hχ hG hL) e he

/-- **An edge of the family over the sources is coCartesian if both its components are.** -/
theorem isCoCartesianEdge_satakeFamily (e : (satakeFamily hχ S) _⦋1⦌)
    (h₁ : IsCoCartesianEdge (globalAutomorphicFamily.proj χ hχ)
      ((pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S).app _ e))
    (h₂ : IsCoCartesianEdge (representationFamily.proj X BG)
      ((pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S).app _ e)) :
    IsCoCartesianEdge (satakeFamily.proj hχ S) e := by
  have := innerFibration_keepColours_of_leftFibrations χ hχ hG hL
  have hK := globalAutomorphicFamily.keepColours_proj χ hχ
  have hB := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  have hB' := hB.of_isPullback (IsPullback.of_hasPullback (automorphicFamily.proj k H X)
    (nerveMap HeckeActionOperad.algebraPart))
  have h : IsCoCartesianEdge (pullback.snd (representationFamily.proj X BG)
      (nerveMap HeckeActionOperad.algebraPart)) ((toColours hK hS.choose).app _ e) := by
    refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
    rwa [← NatTrans.comp_app_apply, pullback.lift_fst]
  have h' := isCoCartesianEdge_fibreProduct (isPullback_toColours hK hS.choose)
    (qZ := pullback.snd (automorphicFamily.proj k H X) (nerveMap HeckeActionOperad.algebraPart))
    (qX := pullback.snd (representationFamily.proj X BG) (nerveMap HeckeActionOperad.algebraPart))
    (pullback.lift_snd _ _ hK) hB'.1
    (isCoCartesianEdge_lift hK hB (isLocallyCoCartesianEdge_keepColours χ hχ)) h₁ h
  rwa [pullback.lift_snd] at h'

end LanglandsTheory

end
