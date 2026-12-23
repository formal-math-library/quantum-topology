/-
The fundamental group of the product of the two-sphere and the circle.
-/
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.TwistedAlexander.CircleProduct

/-!
# The fundamental group of the product of the two-sphere and the circle

It is infinite cyclic, at every base point.
-/

open Metric

namespace FurtherTheory.SkeinFloer

/-- The fundamental group of `S² × S¹` is infinite cyclic. -/
theorem nonempty_fundamentalGroup_sphereCircle_mulEquiv
    (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    Nonempty (FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) y ≃*
      Multiplicative ℤ) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) (by norm_num)
  obtain ⟨f⟩ := AlgebraicTopology.nonempty_fundamentalGroup_circle_prod_mulEquiv
    (F := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) y.swap
  exact ⟨(FundamentalGroup.mulEquivOfHomotopyEquiv
    (Homeomorph.prodComm (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) Circle).toHomotopyEquiv
      y).trans f⟩

end FurtherTheory.SkeinFloer
