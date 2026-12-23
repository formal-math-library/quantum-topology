import Canon.Lemmas.InfinityCat.Stable.SpanCells
import Canon.Lemmas.InfinityCat.Stable.StablePushouts

/-!
# Maps out of the span of the square

The span of the square is covered by its two edges out of the first corner.

## Main results

* `InfinityCat.squareSpan_hom_ext`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}}

/-- Maps out of the span agree when they agree on the two edges out of its first corner. -/
theorem squareSpan_hom_ext {g h : (squareSpan.{u} : SSet.{u}) ⟶ C}
    (e₁ : g.app _ spanEdge₁ = h.app _ spanEdge₁) (e₂ : g.app _ spanEdge₂ = h.app _ spanEdge₂) :
    g = h := by
  have key : ∀ (i : (Δ[1] : SSet.{u}) ⟶ squareSpan.{u}) {c}, SSet.yonedaEquiv i = c →
      g.app _ c = h.app _ c → i ≫ g = i ≫ h := fun i c hc hgh => SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, hc, hgh])
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  rcases x.2 with hx | hx
  · rw [(squareSpan_app_eq g x).1 hx, (squareSpan_app_eq h x).1 hx]
    refine ConcreteCategory.congr_hom (NatTrans.congr_app (key _ ?_ e₂) d) x.1.2
    exact Subtype.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  · rw [(squareSpan_app_eq g x).2 hx, (squareSpan_app_eq h x).2 hx]
    refine ConcreteCategory.congr_hom (NatTrans.congr_app (key _ ?_ e₁) d) x.1.1
    exact Subtype.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))

end InfinityCat
