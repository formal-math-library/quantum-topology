import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.LanglandsTheory.Family.PartsEdgeFills
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.ChainBackLifts
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.ForgettingOperator
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.KeptColourPoints
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.NodeBijective
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.TwistAtTuple
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.TwistTransport
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.SatakeDetection

/-!
# Forgetting the colours identifies fibres of the automorphic family

Along an operator that forgets the colours and keeps the labels of the module, the fibre of the
automorphic family over the start is, by colours and transport, the product of the fibre of colours
and the fibre over the module alone: the points over the parts retract onto the start, the
retraction keeps the half twist on the curve, and over the module alone no colour is twisted.  So
the family over the sources of a map of colours is unital as soon as one label acts as a
projection.

See more: Gaitsgory's outline of geometric Langlands for GL(2), section 4.

## Main results

* `LanglandsTheory.identifiesFibre_forgetting`: the identification of the fibres.
* `LanglandsTheory.isUnitalAt_satakeFamily_of_actsAsProjection`: the unit clause from one label.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad SSet
open LanglandsSpectral (vertexBase globalProjection localProjection quasicategory_moduleBase
  hasPartitionExtensions_moduleFamilyProj innerFibration_proj_of_leftFibration
  leftFibrations_globalOperations leftFibrations_localOperations)

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hG hL hA

/-- **Forgetting the colours identifies the fibre**: along an operator without scalars in which no
colour acts and whose labels are those of the module, colours and the value are an equivalence to
a product. -/
theorem identifiesFibre_forgetting {Y : HeckeActionOperad.{u + 1}} {t : ℕ}
    (f : Y ⟶ moduleObject t) (hY : Y.scalars.card = 0) (hact : ∀ a, f.act a = none)
    (hlabel : Function.Bijective f.label) :
    IdentifiesFibre (globalAutomorphicFamily.keepColours_proj χ hχ) f := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have hpart := hasPartitionExtensions_moduleFamilyProj k
  have hW := leftFibrations_globalOperations χ hχ hG
  have : InnerFibration (globalProjection χ hχ) :=
    innerFibration_proj_of_leftFibration _ _ hW hp hpart
  have : InnerFibration (localProjection k H X) :=
    innerFibration_proj_of_leftFibration _ _ (leftFibrations_localOperations hL) hp hpart
  let ω := globalOperations χ hχ
  let β := pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)
  let σ : ComposableArrows HeckeActionOperad.{u + 1} 1 := ComposableArrows.mk₁ f
  have hleaf : ∀ x : SubOperation toFinPtd σ, x.leaves.card = 1 :=
    card_leaves_forgetting f hY hact
  have hlow : LiftsAlongParts ω β σ := liftsAlongParts_forgetting χ hχ f hact
    (fun i => (Fin.cast hY i).elim0) hlabel
  obtain ⟨ret, hret, hsect, hfst⟩ := exists_partRetraction hleaf hW (hlow.lowering const_zero_le)
  let r₁ : Fin (toFinPtd.obj ((levelTuple σ 1).obj 0)).card :=
    ModuleOperation.modulePosition (moduleObject.{u + 1} t)
  have hu₀ : (levelPoints ω σ 1 ≫ ret) ≫ vertexBase ω β (levelTuple σ 0) =
      vertexBase ω β (levelTuple σ 1) := by
    rw [Category.assoc, hret]
    exact partPoints.restrict_base ω β σ _
  have hb₀ := hlow.hasBackwardLifts ((toCollapsedPart hleaf).app (levelPart 1 r₁))
  have hb₁ := hlow.hasBackwardLifts (LanglandsSpectral.lowerHom const_zero_le (levelPart 1 r₁))
  have hcurve := isHalfTwistedOnCurve_retraction_iff (χ := χ) (hχ := hχ) hG hret hsect hfst
    (r₁ := r₁) rfl (startRoot_forgetting f hleaf) (root_lowerPart_forgetting f r₁) hb₀ hb₁ hu₀
  -- over the tuples of the levels
  suffices key : ∀ {s t₁ : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌}, s = levelTuple σ 0 →
      t₁ = levelTuple σ 1 → ∀ e : Edge s t₁, e.edge = σ →
        ∃ F : (fibre (globalAutomorphicFamily.proj χ hχ) s : SSet.{u + 1}) ⟶
            fibre (globalAutomorphicFamily.proj χ hχ) t₁,
          IsAssociatedFunctor (globalAutomorphicFamily.proj χ hχ) e F ∧ InfinityCat.IsEquivalence
            (lift (colourMap (globalAutomorphicFamily.keepColours_proj χ hχ) s) F) from
    key (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl) (nerve.edgeMk f) rfl
  intro s t₁ hs ht e he
  subst hs ht
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hA e
  refine ⟨F, hF, isEquivalence_lift_keep_transport (ι₁ := algebraEmbedding)
    (α₁ := keptColourDgPoints χ hχ) (hω₁ := keptColourDgPoints_operations χ hχ)
    (hβ₁ := pullback.lift_snd _ _ _) hp hA (isClosedUnderEquivalences_globalAutomorphic χ hχ)
    isClosedUnderEquivalences_isHalfTwisted hret hsect
    (fun e₁ he₁ hcc => fillsHornsOverEdge_of_liftsAlongParts hW hp hpart (he₁.symm ▸ hlow) hcc)
    (bijective_keptPosition_forgetting f hY)
    (descends_retractedPosition hret hfst hp.1 hW hsect (eq_modulePosition_forgetting f) hb₀ hb₁
      (startRoot_forgetting f hleaf))
    (fun a => isEquivalenceOver_keptPointsAt_keptColourDgPoints χ hχ hL _) hu₀ (fun v => ?_) he hF
    ?_⟩
  · refine ⟨fun h => ⟨h.2, (hcurve v).1 h.1, ?_⟩, fun h => ⟨(hcurve v).2 h.2.1, h.1⟩⟩
    exact isHalfTwisted_keepColours_of_card_eq_zero χ hχ _ fun i => rfl
  · refine (colourMap_ι_assoc (globalAutomorphicFamily.keepColours_proj χ hχ) (levelTuple σ 0)
      (automorphicFamily k H X).ι).trans ?_
    exact congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)

/-- **The unit clause of the sources from one label**: the colours of a unit act as units as soon
as the colour beside the module without labels acts as a projection. -/
theorem isUnitalAt_satakeFamily_of_actsAsProjection {BG : Prestack k}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    {U : ℕ → (representationFamily X BG) _⦋0⦌ → Prop}
    (hU : ∀ n v, U n v →
      ∃ v' : (colourFibre (representationFamily.proj X BG) (heckeObject n)) _⦋0⦌, v'.1 = v ∧
        AreNaturallyEquivalent (SSet.const v' : Δ[0] ⟶ _)
          (SSet.const (sectionColour (unitRepresentations X BG)
            (unitRepresentations_proj X BG) (heckeObject n))))
    (hone : ActsAsProjection (satakeFamily_colours_proj hχ hS) 0
      (sectionColour (unitRepresentations X BG) (unitRepresentations_proj X BG)
        (heckeObject 0))) :
    IsUnitalAt (satakeFamily.proj hχ S)
      (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) U :=
  isUnitalAt_satakeFamily_of_identifiesFibre hχ hS hG hL hA hU
    (fun n => identifiesFibre_forgetting hχ hG hL hA (forgetHecke n) rfl (act_forgetHecke n)
      (bijective_label_forgetHecke n))
    (fun n => identifiesFibre_forgetting hχ hG hL hA (forgetLater 0 n) rfl (act_forgetLater 0 n)
      (bijective_label_forgetLater 0 n))
    (fun n => identifiesFibre_forgetting hχ hG hL hA (forgetFirst 0 n ≫ forgetHecke n) rfl
      (act_forgetFirst_comp_forgetHecke n) (bijective_label_forgetFirst_comp_forgetHecke n))
    hone

end LanglandsTheory

end
