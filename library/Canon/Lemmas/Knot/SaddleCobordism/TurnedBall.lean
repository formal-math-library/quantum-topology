/-
The turns of the saddles keep oriented coordinate balls.
-/
import Canon.Lemmas.Knot.SaddleCobordism.SaddleTetra

/-!
# Turned balls

## Main result

* `Skein.IsOrientedBall.comp_saddleTurn`: an oriented coordinate ball, turned so that the picture
  `2` goes to the picture `j`, is an oriented coordinate ball.
-/

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- An oriented coordinate ball, turned so that the picture `2` goes to the picture `j`, is an
oriented coordinate ball. -/
theorem Skein.IsOrientedBall.comp_saddleTurn {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : Skein.IsOrientedBall o φ) (j : ZMod 3) :
    Skein.IsOrientedBall o (φ ∘ Knot.saddleTurn j) := by
  fin_cases j
  · exact hφ.comp_thirdTurn.comp_thirdTurn
  · exact hφ.comp_thirdTurn
  · exact hφ
