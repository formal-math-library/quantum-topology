import Canon.Lemmas.InfinityCat.LMLinear.Proofs.InertArrows

/-!
# Functors over `LM^⊗` and the coCartesian edges of inert arrows

A functor `F : O ⟶ O'` over `LM^⊗` that preserves inert edges gives a map `M^⊛ ⟶ N^⊛` of the
simplicial sets of inert arrows.  If `F` preserves coCartesian edges, then so does this map, over
`N(Δᵒᵖ)`.

## Main results

* `InfinityCat.LMLinear.isCoCartesianEdge_basePart_app`: this preservation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)
open FurtherTheory FurtherTheory.WeakEnrichment

noncomputable section

namespace InfinityCat.LMLinear

variable {O O' : SSet.{u}} {q : O ⟶ lmNerve.{u}} {q' : O' ⟶ lmNerve.{u}} {F : O ⟶ O'}
  {Φ : (lmNaturalInert q : SSet.{u}) ⟶ lmNaturalInert q'}

/-- The start of the image of an inert arrow. -/
theorem arrowPart_arrowEnd_app (hΦ : Φ ≫ arrowPart q' = arrowPart q ≫ (ihom (Δ[1] : SSet.{u})).map F)
    (i : Fin 2) (e : (lmNaturalInert q : SSet.{u}) _⦋1⦌) :
    (arrowPart q' ≫ arrowEnd O' i).app _ (Φ.app _ e) =
      F.app _ ((arrowPart q ≫ arrowEnd O i).app _ e) := by
  have h : Φ ≫ arrowPart q' ≫ arrowEnd O' i = (arrowPart q ≫ arrowEnd O i) ≫ F := by
    rw [← Category.assoc, hΦ, Category.assoc, map_arrowEnd, Category.assoc]
  exact congrArg (fun φ => φ.app (op ⦋1⦌) e) h

/-- **A functor over `LM^⊗` that preserves coCartesian edges preserves those of `M^⊛`.** -/
theorem isCoCartesianEdge_basePart_app (hq : IsCoCartesianFibration q)
    (hq' : IsCoCartesianFibration q')
    (hΦ : Φ ≫ arrowPart q' = arrowPart q ≫ (ihom (Δ[1] : SSet.{u})).map F)
    (hF : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (F.app _ e))
    {e : (lmNaturalInert q : SSet.{u}) _⦋1⦌} (he : IsCoCartesianEdge (basePart q) e) :
    IsCoCartesianEdge (basePart q') (Φ.app _ e) := by
  rw [isCoCartesianEdge_basePart_iff hq', arrowPart_arrowEnd_app hΦ]
  exact hF _ ((isCoCartesianEdge_basePart_iff hq).1 he)

end InfinityCat.LMLinear
