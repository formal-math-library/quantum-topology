import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Proofs.Detection
import Canon.Lemmas.InfinityCat.Proofs.PresheafOperad.Colimits

/-!
# Presheaves keep composite algebras

A symmetric monoidal functor that keeps colimits carries composite algebras to composite algebras.
This applies to the functor from small infinity-categories to their presheaves.

## Main results

* `InfinityCat.DeltaAlg.IsComposite.comp_functor`
* `InfinityCat.DeltaAlg.IsComposite.comp_presheafFunctor`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

section

variable {V V₁ C C₁ : SSet.{u}} {q : V ⟶ NFin.{u}} {q₁ : V₁ ⟶ NFin.{u}} {U : V₁ ⟶ V} {n : ℕ}
  {p : C ⟶ NDelta.{u} n} {t : C ⟶ V} {p₁ : C₁ ⟶ NDelta.{u} n} {t₁ : C₁ ⟶ V₁} {W : C₁ ⟶ C}
  {I : Fin n → SimplexCategory} {M : NDelta.over.{u} I ⟶ C₁}

/-- **Symmetric monoidal functors keep composite algebras** if they keep the colimits by which
these are defined. -/
theorem DeltaAlg.IsComposite.comp_functor (hM : DeltaAlg.IsComposite p₁ I M)
    (hq : IsSymmetricMonoidal q) (hq₁ : IsCoCartesianFibration q₁)
    (hg : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r)
    (hU : U ≫ q = q₁) (hUc : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge q (U.app _ e))
    (hd : ∀ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I, PreservesColimitsOfShape
      (nerve (DeltaN.ActCell ξ)ᵒᵖ) (fibreMap U hU (NFin.pt 1)))
    (ht : IsCutPullback q p t) (ht₁ : IsCutPullback q₁ p₁ t₁) (hWt : W ≫ t = t₁ ≫ U)
    (hWp : W ≫ p = p₁) : DeltaAlg.IsComposite p I (M ≫ W) := by
  refine ⟨isDeltaMonoidal_of_isPullback_cut ht hq, fun k D r hr => hg D r
    (IsDeltaOfSymmetric.of_isUnderlyingMonoidal ⟨t, ht⟩ hr),
    ⟨by rw [Category.assoc, hWp, hM.2.2.1.1], fun e he he' => isCoCartesianEdge_app_of_isCutPullback
      hq.1 hq₁ hUc ht ht₁ hWt (hM.2.2.1.2 e he he')⟩, fun ξ => ?_⟩
  obtain ⟨G, k, x, h₁, h₂, h₀, hk⟩ := hM.2.2.2 ξ
  obtain ⟨G', h₁', h₂', h₀'⟩ := factorsThrough_comp_fibreMap hq.1 hq₁ hUc ht ht₁ hWt hWp
    ⟨G, h₁, h₂, h₀⟩
  refine ⟨G', _, (fibreMap W hWp _).app _ x, h₁'.trans (Category.assoc _ _ _), h₂', h₀', ?_⟩
  obtain ⟨ε₁, hε₁⟩ := exists_deltaUnderlying_iso_of_isPullback_cut ht₁
  obtain ⟨ε, hε⟩ := exists_deltaUnderlying_iso_of_isPullback_cut ht
  have w : ε₁.hom ≫ fibreMap U hU (NFin.pt 1) = fibreMap W hWp _ ≫ ε.hom := by
    rw [← cancel_mono (underlying q).ι, Category.assoc, Category.assoc, hε]
    exact ((reassoc_of% hε₁) U).trans (congrArg (_ ≫ ·) hWt.symm)
  have h := hd ξ _ _ (hk.comp_iso ε₁)
  rw [Category.assoc] at h
  refine (isColimitCocone_comp_iso_iff ε.hom _ _).1 ?_
  rw [Category.assoc]
  exact (congrArg (fun φ => IsColimitCocone (k ≫ φ) (φ.app _ x)) w).mp h

end

variable {V C C₁ : SSet.{w + 1}} {q : V ⟶ NFin.{w + 1}}
  {φ : SSet.uliftFunctor.{w + 2}.obj V ⟶ PrLTensor.{w, w + 1}} {n : ℕ}
  {p : C ⟶ NDelta.{w + 1} n} {t : C ⟶ V} {p₁ : C₁ ⟶ NDelta.{w + 1} n}
  {t₁ : C₁ ⟶ CatInftyTimes.{w}} {W : C₁ ⟶ C} {I : Fin n → SimplexCategory}
  {M : NDelta.over.{w + 1} I ⟶ C₁}

/-- **Presheaves keep composite algebras** of small infinity-categories. -/
theorem DeltaAlg.IsComposite.comp_presheafFunctor (hM : DeltaAlg.IsComposite p₁ I M)
    (P : PresheafFunctor q φ) (hq : IsSymmetricMonoidal q) (hφ : IsEquivalence φ)
    (h : φ ≫ PrLTensor.proj = SSet.uliftFunctor.{w + 2}.map q ≫ NFin.ofULift)
    (ht : IsCutPullback q p t) (ht₁ : IsCutPullback CatInftyTimes.proj p₁ t₁)
    (hWt : W ≫ t = t₁ ≫ P.functor) (hWp : W ≫ p = p₁) : DeltaAlg.IsComposite p I (M ≫ W) :=
  hM.comp_functor hq CatInftyTimes.isCoCartesianFibration_proj
    (fun D r hr => hasGoodRelativeTensorProducts_of_prLTensor hq.1 hφ h hr) P.functor_proj
    P.isCoCartesianEdge (fun ξ => P.preservesColimitsOfShape hq.1 hφ h fun d => by
      have : Small.{w} (DeltaN.{w + 1} n) := small_of_injective ULift.down_injective
      have : Small.{w} (DeltaN.ActCell ξ) := inferInstanceAs (Small.{w} (Subtype _))
      have : Small.{w} (DeltaN.ActCell ξ)ᵒᵖ := small_of_injective Opposite.unop_injective
      exact small_nerve_obj_of_locallySmall _ d) ht ht₁ hWt hWp

end InfinityCat
