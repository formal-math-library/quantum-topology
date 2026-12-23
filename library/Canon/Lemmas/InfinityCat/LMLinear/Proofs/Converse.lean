import Canon.Lemmas.InfinityCat.LMLinear.KeptMorphisms
import Canon.Lemmas.InfinityCat.LMLinear.LimitFamily
import Canon.Lemmas.InfinityCat.LMLinear.Proofs.AssociatedMap
import Canon.Lemmas.InfinityCat.LMLinear.SegalCoefficient

/-!
# Left-tensored infinity-categories come from `LM^⊗`

An infinity-category left tensored over a monoidal one in the model over `N(Δᵒᵖ)` comes from one in
the model over `LM^⊗` (Lurie, *Higher algebra*, Remark 4.2.2.25).

## Main results

* `InfinityCat.LMLinear.exists_isLeftTensored`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open FurtherTheory FurtherTheory.WeakEnrichment

noncomputable section

namespace InfinityCat.LMLinear

/-- **Every infinity-category left tensored over a monoidal one comes from `LM^⊗`**: for
`r : M ⟶ A` there is a left-tensored `q : O ⟶ LM^⊗` whose infinity-category `M^⊛`, with its map to
the monoidal infinity-category of `q`, is equivalent to `r`. -/
theorem exists_isLeftTensored {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
    (h : IsLeftTensored p r) :
    ∃ (O : SSet.{u}) (q : O ⟶ lmNerve.{u}) (v : algebraPart q ⟶ A)
      (μ : (lmNaturalInert q : SSet.{u}) ⟶ M), SSet.IsLeftTensored q ∧ IsEquivalence v ∧
        IsEquivalence μ ∧ v ≫ p = algebraProj q ∧ μ ≫ r = toAlgebraPart q ≫ v := by
  obtain ⟨E, P, hP, hr, hs⟩ := exists_splitsLetters h
  have hQ : IsCoCartesianFibration (P ≫ cylinderIso.hom) := hP.of_isPullback
    (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 E) _ P cylinderIso.{u}.inv)
  obtain ⟨O, q, hq, ε, hε, w⟩ := exists_isLeftTensored_of_splitsLetters hQ hs
  obtain ⟨μ, v, hμ, hv, hvp, hμr⟩ := exists_isEquivalence_comp_eq
    (isCoCartesianFibration_of_isLeftTensored hq) hP hr h.isIsofibration hε w
  exact ⟨O, q, v, μ, hq, hv, hμ, hvp, hμr⟩

end InfinityCat.LMLinear
