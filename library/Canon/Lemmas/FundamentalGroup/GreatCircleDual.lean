import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.GreatCircleLoops

/-!
# The dual great circle in the complement of a great circle of the 3-sphere

The complement of the great circle `x 2 = x 3 = 0` of the 3-sphere is an open solid torus.  The
circle `z ↦ (0, 0, re z, im z)`, given by `Sphere3.ofCircle`, is an embedded circle in it, a core
of the solid torus, and the loop running once around it has winding number one.

* `Sphere3.isEmbedding_ofCircle`: the map is an embedding of the circle.
* `Sphere3.fundamentalGroupGreatCircleCompl_circleLoop_ofCircle`: its loop has winding number one.
-/

namespace Sphere3

open FundamentalGroup

/-- The dual great circle is an embedded circle in the complement of the great circle. -/
theorem isEmbedding_ofCircle : Topology.IsEmbedding (ofCircle : Circle → ↥(greatCircleᶜ)) :=
  (ofCircle.continuous.isClosedEmbedding
    (Function.LeftInverse.injective toCircle_ofCircle)).isEmbedding

/-- The loop running once around the dual great circle has winding number one in the
complement of the great circle. -/
theorem fundamentalGroupGreatCircleCompl_circleLoop_ofCircle :
    fundamentalGroupGreatCircleCompl (ofCircle 1)
        (fromPath (Path.Homotopic.Quotient.mk (circleLoop ofCircle))) =
      Multiplicative.ofAdd 1 := by
  refine (fundamentalGroupGreatCircleCompl_eq_iff (circleLoop ofCircle)
    ⟨fun s => 2 * Real.pi * s, by fun_prop⟩ (fun s => ?_) 1).2 ?_
  · show Circle.exp (2 * Real.pi * s) = toCircle (ofCircle (Circle.exp (2 * Real.pi * s)))
    rw [toCircle_ofCircle]
  · simp

end Sphere3
