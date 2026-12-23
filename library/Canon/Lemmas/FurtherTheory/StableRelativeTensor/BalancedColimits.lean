import Canon.Lemmas.FurtherTheory.RelativeTensor.BarEnds
import Canon.Lemmas.InfinityCat.Multilinear.Basic
import Canon.Lemmas.InfinityCat.PresentableTensor.InvertedColimit
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackFree

/-!
# Colimits of balanced functors

For two tensored infinity-categories, a small colimit of balanced functors that preserve small
colimits in each variable is again such a functor.  Inverting an edge passes to colimits, and over
`[0]`, where the bar construction is a product, colimits of functors are formed pointwise.

## Main results

* `FurtherTheory.isClosedUnderSmallColimits_balancedFunctors`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory

variable {A M N E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- **Colimits of balanced functors.**  The balanced functors that preserve small colimits in each
variable are closed under small colimits of functors, when the target has small colimits. -/
theorem isClosedUnderSmallColimits_balancedFunctors [Quasicategory E]
    (hr : IsCoCartesianFibration (r ≫ p)) (hl : IsLeftTensored p l)
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) :
    IsClosedUnderSmallColimits.{w} ((ihom (pullback r l)).obj E)
      {x | IsBalancedCocontinuous.{w} p r l ((homVertexEquiv (pullback r l) E).symm x)} := by
  intro K hK q c hq hc
  have := hr.1
  have := hl.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre (r ≫ p) _
  have : Quasicategory (tensoredUnderlying p l : SSet.{u}) := quasicategory_fibre (l ≫ p) _
  obtain ⟨-, -, j, h₁, h₂⟩ := isEquivalence_barEnds_of_isLeftTensored hr hl
  have key {X : SSet.{u}} [Quasicategory X]
      (a : X ⟶ (tensoredUnderlying p r : SSet.{u}) ⊗ (tensoredUnderlying p l : SSet.{u}))
      (ha : ∀ H : (tensoredUnderlying p r : SSet.{u}) ⊗ (tensoredUnderlying p l : SSet.{u}) ⟶ E,
        PreservesColimitsInEachVariable.{w} H → SSet.PreservesSmallColimits.{w} (a ≫ H)) :
      SSet.PreservesSmallColimits.{w}
        (a ≫ j ≫ (fibre _ _).ι ≫ (homVertexEquiv _ E).symm (coconeApex c)) := by
    have hc' := preservesSmallColimits_of_isColimitCocone hE hK (isColimitCocone_comp_pre (hE K hK)
      (a ≫ j ≫ (fibre _ _).ι) (isColimitCocone_of_sset hc)) fun k => ?_
    · rw [homOfVertex_pre, Category.assoc, Category.assoc] at hc'
      exact hc'
    · obtain ⟨-, H, hH, e⟩ := hq k
      have e₁ := e.comp_left (a ≫ j)
      have e₂ := (h₂.comp_left a).comp_right H
      rw [← Category.assoc, ι₀_coconeCylinder, NatTrans.comp_app_apply, homOfVertex_pre]
      simp only [Category.assoc, Category.comp_id] at e₁ e₂ ⊢
      exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
        (e₁.trans e₂)).2 (ha H hH)
  refine ⟨fun e he => (isInvertibleEdge_iff_edge _).2 <| isClosedUnderSmallColimits_invertsEdges
      (isCocomplete_of_hasColimitsOfShape hE) {e | IsCoCartesianEdge (barToBase p r l) e} K hK q c
      (fun k e he => (isInvertibleEdge_iff_edge _).1 ((hq k).1 e he)) hc e he,
    j ≫ (fibre _ _).ι ≫ (homVertexEquiv _ E).symm (coconeApex c),
    ⟨fun y => key _ fun H hH => hH.1 y, fun x => key _ fun H hH => hH.2 x⟩, ?_⟩
  have e := h₁.comp_right ((fibre _ _).ι ≫ (homVertexEquiv _ E).symm (coconeApex c))
  simpa only [Category.id_comp, Category.assoc] using e

end FurtherTheory
