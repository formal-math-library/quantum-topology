import Canon.Lemmas.InfinityCat.EquivalentOverPullback
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.IsofibrationEquivalence
import Canon.Lemmas.InfinityCat.LMLinear.Proofs.AlgebraMaps
import Canon.Lemmas.InfinityCat.LMLinear.Proofs.Converse
import Canon.Lemmas.InfinityCat.LMLinear.Proofs.LeftTensored
import Canon.Lemmas.LanglandsTheory.Tori.IsofibrationBaseChange

/-!
# Left-tensored infinity-categories come from `LM^⊗`

An infinity-category `q : O ⟶ LM^⊗` that is left tensored over a monoidal one, in the sense of
Lurie, *Higher algebra*, Definition 4.2.1.19, gives the left-tensored infinity-category `M^⊛` of
inert arrows over `N(Δᵒᵖ)`.  Up to equivalence every left-tensored infinity-category of the model
over `N(Δᵒᵖ)` is of this form.

## Main definitions

* `InfinityCat.LMLinear.IsPresentedBy p r q v μ`: the left-tensored infinity-category `r` comes from
  `q`.

## Main results

* `InfinityCat.LMLinear.isLeftTensored_iff_exists_isPresentedBy`: **the two notions of left-tensored
  infinity-categories agree**.
* `InfinityCat.LMLinear.exists_isPresentedBy`: the same for two infinity-categories with one acting
  monoidal infinity-category.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits
open FurtherTheory FurtherTheory.WeakEnrichment

noncomputable section

namespace InfinityCat.LMLinear

variable {A M N O O' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : N ⟶ A}
  {q : O ⟶ lmNerve.{u}} {q' : O' ⟶ lmNerve.{u}} {v : algebraPart q ⟶ A}
  {μ : (lmNaturalInert q : SSet.{u}) ⟶ M}

/-- The infinity-category `r : M ⟶ A`, left tensored over `p : A ⟶ N(Δᵒᵖ)`, *comes from*
`q : O ⟶ LM^⊗` along `v` and `μ`: these are an equivalence over `N(Δᵒᵖ)` of the monoidal
infinity-category of `q` with `A`, and an equivalence over it of the infinity-category `M^⊛` of
inert arrows of `O` with `M`. -/
structure IsPresentedBy (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) (q : O ⟶ lmNerve.{u})
    (v : algebraPart q ⟶ A) (μ : (lmNaturalInert q : SSet.{u}) ⟶ M) : Prop where
  /-- The monoidal infinity-category of `q` is equivalent to `A`. -/
  isEquivalence_algebra : IsEquivalence v
  /-- The infinity-category of inert arrows is equivalent to `M`. -/
  isEquivalence : IsEquivalence μ
  /-- The first equivalence lies over `N(Δᵒᵖ)`. -/
  comp_eq : v ≫ p = algebraProj q
  /-- The second equivalence lies over the first one. -/
  comm : μ ≫ r = toAlgebraPart q ≫ v

/-- **The two notions of left-tensored infinity-categories agree**: the left-tensored
infinity-categories of the model over `N(Δᵒᵖ)` are those that come from an infinity-category over
`LM^⊗` that is left tensored over a monoidal one. -/
theorem isLeftTensored_iff_exists_isPresentedBy : IsLeftTensored p r ↔
    IsDeltaMonoidal 1 p ∧ IsIsofibration r ∧
      ∃ (O : SSet.{u}) (q : O ⟶ lmNerve.{u}) (v : algebraPart q ⟶ A)
        (μ : (lmNaturalInert q : SSet.{u}) ⟶ M),
        SSet.IsLeftTensored q ∧ IsPresentedBy p r q v μ := by
  refine ⟨fun h => ⟨h.isDeltaMonoidal, h.isIsofibration, ?_⟩, ?_⟩
  · obtain ⟨O, q, v, μ, hq, hv, hμ, h₁, h₂⟩ := exists_isLeftTensored h
    exact ⟨O, q, v, μ, hq, hv, hμ, h₁, h₂⟩
  rintro ⟨hp, hr, O, q, v, μ, hq, h⟩
  have := quasicategory_nDelta_one.{u}
  have hp' := hp.isCoCartesianFibration
  have hq' := isLeftTensored_toAlgebraPart hq
  have := hp'.1
  refine Supplements.LeftActions.isLeftTensored_of_isEquivalenceOver hq'
    (h.isEquivalence_algebra.isEquivalenceOver hq'.isDeltaMonoidal.isCoCartesianFibration hp'
      h.comp_eq) (h.isEquivalence.isEquivalenceOver_of_isIsofibration
        (isIsofibration_of_isCoCartesianFibration hq'.isCoCartesianFibration)
        (LanglandsTheory.isIsofibration_comp hr (isIsofibration_of_isCoCartesianFibration hp'))
        (by rw [reassoc_of% h.comm, h.comp_eq])) ?_ hr
  rw [h.comm]
  exact .refl _ _

/-- Two infinity-categories left tensored over one monoidal infinity-category come from
infinity-categories over `LM^⊗`, left tensored over one monoidal infinity-category. -/
theorem exists_isPresentedBy (hr : IsLeftTensored p r) (hr' : IsLeftTensored p r') :
    ∃ (O O' : SSet.{u}) (q : O ⟶ lmNerve.{u}) (q' : O' ⟶ lmNerve.{u})
      (w : lmAlgebraPart q ⟶ lmAlgebraPart q') (hw : w ≫ lmAlgebraProj q' = lmAlgebraProj q)
      (v : algebraPart q' ⟶ A) (μ : (lmNaturalInert q : SSet.{u}) ⟶ M)
      (ν : (lmNaturalInert q' : SSet.{u}) ⟶ N), SSet.IsLeftTensored q ∧ SSet.IsLeftTensored q' ∧
        IsEquivalence w ∧ IsPresentedBy p r q (algebraMap hw ≫ v) μ ∧
          IsPresentedBy p r' q' v ν := by
  have := quasicategory_nDelta_one.{u}
  have hp := hr.isDeltaMonoidal.1
  obtain ⟨-, -, O, q, v₁, μ₁, hq, hμ₁⟩ := isLeftTensored_iff_exists_isPresentedBy.1 hr
  obtain ⟨-, -, O', q', v, ν, hq', hν⟩ := isLeftTensored_iff_exists_isPresentedBy.1 hr'
  obtain ⟨g, hg, -, hgv⟩ := (hν.isEquivalence_algebra.isEquivalenceOver
    (isDeltaMonoidal_algebraProj hq').1 hp hν.comp_eq).exists_inverse
      (isDeltaMonoidal_algebraProj hq').1
  have := hp.1
  have : Quasicategory A := hr.isIsofibration.2.1
  have : Quasicategory M := hr.isIsofibration.1
  have : Quasicategory (algebraPart q') := (isLeftTensored_toAlgebraPart hq').isIsofibration.2.1
  obtain ⟨w, hw, hwe, hwg⟩ := exists_algebraMap_areNaturallyEquivalentOver hq hq' _
    (hμ₁.isEquivalence_algebra.comp hg.isEquivalence)
    (by rw [Category.assoc, hg.1, hμ₁.comp_eq])
  have h₁ : AreNaturallyEquivalentOver p v₁ (algebraMap hw ≫ v) := by
    have e₁ := CatTransfer.areNaturallyEquivalentOver_comp_right (r := p) v hν.comp_eq hwg
    have e₂ := CatTransfer.areNaturallyEquivalentOver_comp_left v₁ hgv
    rw [Category.comp_id, ← Category.assoc] at e₂
    exact LanglandsSpectral.areNaturallyEquivalentOver_trans e₂
      (LanglandsSpectral.areNaturallyEquivalentOver_symm e₁)
  obtain ⟨T, T₀, T₁, hT, hTi⟩ := h₁.exists_invertibleTransformation
  obtain ⟨H, H₀, H₁, hH⟩ := hr.isIsofibration.exists_lift_transformation μ₁
    (toAlgebraPart q ▷ Δ[1] ≫ T) (by rw [ι₀_comp_assoc, T₀, hμ₁.comm]) (hTi.restrict _)
  refine ⟨O, O', q, q', w, hw, v, ι₁ ≫ H, ν, hq, hq', hwe, ⟨?_, ?_, ?_, ?_⟩, hν⟩
  · exact hμ₁.isEquivalence_algebra.of_areNaturallyEquivalent ⟨T, T₀, T₁, hTi⟩
  · exact hμ₁.isEquivalence.of_areNaturallyEquivalent ⟨H, H₀, rfl, hH⟩
  · rw [Category.assoc, hν.comp_eq, algebraMap_algebraProj]
  · rw [Category.assoc, H₁, ι₁_comp_assoc, T₁]

end InfinityCat.LMLinear
