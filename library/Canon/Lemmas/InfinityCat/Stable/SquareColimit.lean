import Canon.Lemmas.InfinityCat.Stable.ConeCriterion
import Canon.Lemmas.InfinityCat.Stable.SquareDuality
import Canon.Lemmas.InfinityCat.Stable.SquareShapes

/-!
# Pushout squares are initial over their spans

The collapse of the cylinder on the horn is the contraction of the square onto its last corner,
restricted to the span.  So pushout squares are initial extensions of their spans.

## Main results

* `InfinityCat.isPushoutSquare_iff_squareSpan`: pushout squares by the contraction.
* `InfinityCat.isInitialExtension_squareSpan_of_isPushoutSquare`: pushout squares are initial
  over their spans.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C : SSet.{u}}

/-- The collapse of the cylinder on the horn is the contraction of the square, on the span. -/
theorem whiskerRight_squareCollapse :
    (squareSpanIsoHorn.{u}.inv ≫ squareSpan.ι) ▷ Δ[1] ≫ squareCollapse = spanCollapse := by
  refine (horn₂₀.isPushout.map (tensorRight (Δ[1] : SSet.{u}))).hom_ext
    (Eq.trans ?_ ι₀₁_spanCollapse.symm) (Eq.trans ?_ ι₀₂_spanCollapse.symm)
  all_goals
    ext d ⟨t, s⟩ <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
  · exact (by decide : ∀ a b : Fin 2,
      max (if (2 : Fin 3).succAbove a = 1 then (1 : Fin 2) else 0) b = max a b) _ _
  · exact (by decide : ∀ a b : Fin 2,
      max (if (2 : Fin 3).succAbove a = 2 then (1 : Fin 2) else 0) b = b) _ _
  · exact (by decide : ∀ a b : Fin 2,
      max (if (1 : Fin 3).succAbove a = 1 then (1 : Fin 2) else 0) b = b) _ _
  · exact (by decide : ∀ a b : Fin 2,
      max (if (1 : Fin 3).succAbove a = 2 then (1 : Fin 2) else 0) b = max a b) _ _

/-- A square is a pushout square exactly when the contraction gives a colimit cocone on its
span. -/
theorem isPushoutSquare_iff_squareSpan [Quasicategory C]
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ↔
      IsColimitCocone (squareSpan.ι ▷ Δ[1] ≫ squareCollapse ≫ z)
        (z.app _ (unitSquareVertex 1 1)) := by
  rw [isPushoutSquare_iff_isColimitCocone, ← whiskerRight_squareCollapse, Category.assoc,
    comp_whiskerRight_assoc]
  refine isColimitCocone_whiskerRight_iff squareSpanIsoHorn.symm _ _ ?_
  rw [ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_squareCollapse, const_comp, comp_const]

/-- A pushout square is an initial extension of its span. -/
theorem isInitialExtension_squareSpan_of_isPushoutSquare [Quasicategory C]
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    IsInitialExtension squareSpan.ι z := by
  refine isInitialExtension_of_isColimitCocone squareSpan (unitSquareVertex 1 1) squareCollapse
    ι₀_squareCollapse ι₁_squareCollapse ?_ (fun m b hb => ?_) z
    ((isPushoutSquare_iff_squareSpan z).1 h)
  · refine Prod.ext ?_ ?_ <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;> (fin_cases l <;> rfl)
  · obtain ⟨h₁, h₂⟩ := not_or.1 hb
    obtain ⟨i, hi⟩ := not_forall.1 h₁
    obtain ⟨j, hj⟩ := not_forall.1 h₂
    have key : ∀ a a' : Fin 2, a ≠ 0 → a ≤ a' → a' = 1 := by decide
    refine Prod.ext ?_ ?_ <;> refine SSet.stdSimplex.ext _ _ fun _ => ?_
    · exact key _ _ hi ((SSet.stdSimplex.asOrderHom b.1).monotone (Fin.le_last i))
    · exact key _ _ hj ((SSet.stdSimplex.asOrderHom b.2).monotone (Fin.le_last j))

end InfinityCat
