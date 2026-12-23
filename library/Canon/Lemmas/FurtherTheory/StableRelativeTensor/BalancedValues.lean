import Canon.Lemmas.FurtherTheory.InfinityCat.FunctorPresentable
import Canon.Lemmas.FurtherTheory.RelativeTensor.BarEnds

/-!
# Balanced functors with values in functors

A functor out of the bar construction of two tensored infinity-categories that takes values in the
functors from `K` to `E` is balanced and preserves small colimits in each variable as soon as its
values at all vertices of `K` are and do.

## Main results

* `FurtherTheory.isBalancedCocontinuous_of_evalAt`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace FurtherTheory

variable {A M N E K : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- **Balanced functors with values in functors.**  A functor to an infinity-category of functors
is balanced and preserves small colimits in each variable if its values are and do. -/
theorem isBalancedCocontinuous_of_evalAt [Quasicategory E]
    (hr : IsCoCartesianFibration (r ≫ p)) (hl : IsLeftTensored p l)
    {G : Limits.pullback r l ⟶ (ihom K).obj E}
    (h : ∀ k, IsBalancedCocontinuous.{w} p r l (G ≫ SSet.evalAt E k)) :
    IsBalancedCocontinuous.{w} p r l G := by
  have := hr.1
  have := hl.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre (r ≫ p) _
  have : Quasicategory (tensoredUnderlying p l : SSet.{u}) := quasicategory_fibre (l ≫ p) _
  obtain ⟨-, -, j, h₁, h₂⟩ := isEquivalence_barEnds_of_isLeftTensored hr hl
  have key {X : SSet.{u}} [Quasicategory X]
      (a : X ⟶ (tensoredUnderlying p r : SSet.{u}) ⊗ (tensoredUnderlying p l : SSet.{u}))
      (ha : ∀ H : (tensoredUnderlying p r : SSet.{u}) ⊗ (tensoredUnderlying p l : SSet.{u}) ⟶ E,
        PreservesColimitsInEachVariable.{w} H → SSet.PreservesSmallColimits.{w} (a ≫ H)) :
      SSet.PreservesSmallColimits.{w} (a ≫ j ≫ (fibre _ _).ι ≫ G) := by
    refine preservesSmallColimits_of_evalAt fun k => ?_
    obtain ⟨-, H, hH, e⟩ := h k
    have e₁ := e.comp_left (a ≫ j)
    have e₂ := (h₂.comp_left a).comp_right H
    simp only [Category.assoc, Category.comp_id] at e₁ e₂ ⊢
    exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
      (e₁.trans e₂)).2 (ha H hH)
  refine ⟨fun e he => (isInvertibleEdge_iff_edge _).2 <| isInvertibleEdge_of_components _ fun k =>
      (isInvertibleEdge_iff_edge _).1 ((h k).1 e he), j ≫ (fibre _ _).ι ≫ G,
    ⟨fun y => key _ fun H hH => hH.1 y, fun x => key _ fun H hH => hH.2 x⟩, ?_⟩
  have e := h₁.comp_right ((fibre _ _).ι ≫ G)
  simpa only [Category.id_comp, Category.assoc] using e

end FurtherTheory
