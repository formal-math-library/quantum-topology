import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.IdentifiesFibre
import Canon.Lemmas.LanglandsTheory.HeckeAction.ForgettingScalars
import Canon.Lemmas.LanglandsTheory.HeckeAction.FullPositionTriples
import Canon.Lemmas.LanglandsTheory.HeckeAction.KeptScalarPoints

/-!
# The automorphic family over a tuple

Along an operator that forgets colours and scalars and keeps the labels of the module, the fibre of
the automorphic family over the start is, by colours, scalars and transport, the product of the
fibre of colours, the fibre of scalars and the fibre over the module alone.

See more: Gaitsgory's outline of geometric Langlands for GL(2), section 4.

## Main results

* `LanglandsTheory.exists_isEquivalence_forgettingScalars`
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

/-- The restriction to scalars lies over forgetting the colours and the module. -/
theorem keepScalars_proj : globalAutomorphicFamily.keepScalars χ hχ ≫ scalarFamily.proj k =
    globalAutomorphicFamily.proj χ hχ ≫ nerveMap scalarPart :=
  rfl

include hG hL hA

/-- **The automorphic family over a tuple**: along an operator in which no colour and no scalar
acts and whose labels are those of the module, colours, scalars and the value are an equivalence to
a product. -/
theorem exists_isEquivalence_forgettingScalars {Y : HeckeActionOperad.{u + 1}} {t : ℕ}
    (f : Y ⟶ moduleObject t) (hact : ∀ a, f.act a = none)
    (hscalars : ∀ i, f.scalars i ≠ MarkedPos.marked ()) (hlabel : Function.Bijective f.label) :
    ∃ F : (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
        fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (moduleObject t)),
      IsAssociatedFunctor (globalAutomorphicFamily.proj χ hχ) (nerve.edgeMk f) F ∧
        InfinityCat.IsEquivalence
          (lift (colourMap (globalAutomorphicFamily.keepColours_proj χ hχ) _)
            (lift (colourMap (keepScalars_proj hχ) _) F)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have hpart := hasPartitionExtensions_moduleFamilyProj k
  have hW := leftFibrations_globalOperations χ hχ hG
  have : InnerFibration (globalProjection χ hχ) :=
    innerFibration_proj_of_leftFibration _ _ hW hp hpart
  have : InnerFibration (localProjection k H X) :=
    innerFibration_proj_of_leftFibration _ _ (leftFibrations_localOperations hL) hp hpart
  have := innerFibration_scalarFamily_proj k
  let ω := globalOperations χ hχ
  let β := pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)
  let σ : ComposableArrows HeckeActionOperad.{u + 1} 1 := ComposableArrows.mk₁ f
  have hleaf : ∀ x : SubOperation toFinPtd σ, x.leaves.card = 1 :=
    card_leaves_forgettingScalars f hact hscalars
  have hlow : LiftsAlongParts ω β σ := liftsAlongParts_forgetting χ hχ f hact hscalars hlabel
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
            (lift (colourMap (globalAutomorphicFamily.keepColours_proj χ hχ) s)
              (lift (colourMap (keepScalars_proj hχ) s) F)) from
    key (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl) (nerve.edgeMk f) rfl
  intro s t₁ hs ht e he
  subst hs ht
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hA e
  refine ⟨F, hF, isEquivalence_lift_keep_keep_transport (ι₁ := algebraEmbedding)
    (ι₂ := scalarEmbedding)
    (α₁ := keptColourDgPoints χ hχ) (hω₁ := keptColourDgPoints_operations χ hχ)
    (hβ₁ := pullback.lift_snd _ _ _) (α₂ := keptScalarDgPoints χ hχ)
    (hω₂ := keptScalarDgPoints_operations χ hχ) (hβ₂ := pullback.lift_snd _ _ _) hp hA
    (isClosedUnderEquivalences_globalAutomorphic χ hχ)
    isClosedUnderEquivalences_isHalfTwisted hret hsect
    (fun e₁ he₁ hcc => fillsHornsOverEdge_of_liftsAlongParts hW hp hpart (he₁.symm ▸ hlow) hcc)
    (bijective_keptPosition_forgettingScalars f)
    (descends_retractedPosition hret hfst hp.1 hW hsect (eq_modulePosition_forgetting f) hb₀ hb₁
      (startRoot_forgetting f hleaf))
    (fun a => isEquivalenceOver_keptPointsAt_keptColourDgPoints χ hχ hL _)
    (fun a => isEquivalenceOver_keptPointsAt_keptScalarDgPoints χ hχ _) hu₀ (fun v => ?_) he hF
    ?_ ?_⟩
  · refine ⟨fun h => ⟨h.2, (hcurve v).1 h.1, ?_⟩, fun h => ⟨(hcurve v).2 h.2.1, h.1⟩⟩
    exact isHalfTwisted_keepColours_of_card_eq_zero χ hχ _ fun i => rfl
  · refine (colourMap_ι_assoc (globalAutomorphicFamily.keepColours_proj χ hχ) (levelTuple σ 0)
      (automorphicFamily k H X).ι).trans ?_
    exact congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)
  · exact colourMap_ι (keepScalars_proj hχ) (levelTuple σ 0)

end LanglandsTheory

end
