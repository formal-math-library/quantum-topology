import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.Stable.SquareTransfer

/-!
# The last corner of a null pushout square

Pushout squares with the same upper edge and zero lower left corners have isomorphic last
corners.

## Main results

* `InfinityCat.nonempty_iso_corner_of_isPushoutSquare`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

/-- Two null pushout squares with the same upper edge have isomorphic last corners in the
homotopy category. -/
theorem nonempty_iso_corner_of_isPushoutSquare [Quasicategory C]
    {z z₀ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hz : IsZeroVertex C (z.app _ (unitSquareVertex 0 1)))
    (hz₀ : IsZeroVertex C (z₀.app _ (unitSquareVertex 0 1)))
    (htop : z₀.app _ (unitSquareEdge 0 0 1 0).edge = z.app _ (unitSquareEdge 0 0 1 0).edge)
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (h₀ : IsPushoutSquare ((unitSquareTriangle 0 1).map z₀) ((unitSquareTriangle 1 0).map z₀)) :
    Nonempty (hoObj (z.app _ (unitSquareVertex 1 1)) ≅
      hoObj (z₀.app _ (unitSquareVertex 1 1))) := by
  obtain ⟨b, hb⟩ := exists_invertible_span hz hz₀ htop
  obtain ⟨I⟩ := hb
  obtain ⟨E, -, hE⟩ := IsInitialOver.exists_invertible_lift
    (isInitialExtension_squareSpan_of_isPushoutSquare z h)
    (isInitialExtension_squareSpan_of_isPushoutSquare z₀ h₀)
    (b.ofEq (pre_app_homVertexEquiv _ _).symm (pre_app_homVertexEquiv _ _).symm) (I.ofEq rfl)
  obtain ⟨J⟩ := hE
  let ev := SSet.evalAt C (unitSquareVertex.{u} 1 1)
  let E' : Edge (z.app _ (unitSquareVertex 1 1)) (z₀.app _ (unitSquareVertex 1 1)) :=
    (E.map ev).ofEq (evalAt_app_diagramVertex z _) (evalAt_app_diagramVertex z₀ _)
  have : IsIso (Truncated.HomotopyCategory.homMk E'.toTruncated) :=
    isIso_homMk_of_invStruct ((J.map ev).ofEq rfl)
  exact ⟨@asIso _ _ _ _ _ this⟩

end InfinityCat

end
