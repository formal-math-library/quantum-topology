/-
The degree of the zip and the unzip at a curl.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CurlZip
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepsDegree

/-!
# The degree of the foams at the crossing of a curl

* `GlFoam.CurlZip.degree_membrane`: for `gl_2` the membrane from the resolution with a thick edge
  of a positive curl to the smoothing has degree one.
-/

namespace GlFoam.CurlZip

open Witness DrawnDiagram IntegerWebs ResolutionValues

/-- For `gl_2` the foam from the thick edge of a positive curl to its smoothing has degree one. -/
theorem degree_membrane {r r' : (curl true 1 one_pos).State} (hr : (r 0 : ℕ) = 1)
    (hr' : (r' 0 : ℕ) = 0) {P : Fin 4 → ℝ × ℝ}
    (hs : IsSquareStep ((curl true 1 one_pos).resolution r)
      ((curl true 1 one_pos).resolution r') P)
    (hP : P = ![(curl true 1 one_pos).node (0 : Fin 1) 6, (curl true 1 one_pos).node (0 : Fin 1) 7,
      (curl true 1 one_pos).node (0 : Fin 1) 4, (curl true 1 one_pos).node (0 : Fin 1) 5]) :
    (FoamBetween.membrane hs).toDecoratedFoam.degree 2 = 1 := by
  classical
  let D := curl true 1 one_pos
  obtain ⟨γ, γ', ⟨hγ, hb⟩, hγ', hb'⟩ := exists_colourings hr hr' 0
  obtain ⟨cW, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (colourMatrix_ne_zero hr hr' hs 0 hγ hb hγ' hb')
  exact D.degree_membrane_resolution hs (.inr hP) (.inr (by rw [hr, hr'])) cW
    ((D.isThinning_pieceThickness r).isFillable (N := 2) _
      ((FoamBetween.membrane hs).isColouring_bottomPigments cW))
    ((D.isThinning_pieceThickness r').isFillable (N := 2) _
      ((FoamBetween.membrane hs).isColouring_topPigments cW))

end GlFoam.CurlZip
