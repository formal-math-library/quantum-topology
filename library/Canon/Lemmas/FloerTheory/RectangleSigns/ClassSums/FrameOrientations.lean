/-
The orientations of the rectangles in the four turned frames.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Setting
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnedFrame
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedClass

/-!
# The orientations in four frames

A framed quadruple turned once, twice and three times frames the rectangles turned as often, so
one system of signs for the ends gives four orientations, one in each frame.

## Main definitions

* `FloerTheory.RectangleSigns.frameOrientation`: the orientation in the `p`-th frame.
-/

open HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {Ta Tb Tc Td : Set (SymmetricProductSpace S d)}

/-- The orientation by the system `sgn` of the rectangles turned `p` times, with the vertices `x`,
`y`, `z`, `v` before the turns. -/
def frameOrientation (J : RectangleFields S d) (F : FramedQuadruple (d := d) Ta Tb Tc Td)
    (sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
      (ℝ × ℝ → RealLinearMaps d) → RectangleBorder d hH → ℤ)
    (x y z v : SymmetricProductSpace S d) : Fin 4 → RectangleSignFunction S d :=
  ![rectangleOrientation J F sgn x y z v,
    rectangleOrientation (turnedFamily J) F.turned sgn y z v x,
    rectangleOrientation (turnedFamily (turnedFamily J)) F.turned.turned sgn z v x y,
    rectangleOrientation (turnedFamily (turnedFamily (turnedFamily J))) F.turned.turned.turned sgn
      v x y z]

end FloerTheory.RectangleSigns

end
