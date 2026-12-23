/-
The standard torus of the sphere is based at another point.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.TorusNeck
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram

/-!
# Basepoints of the standard diagrams of the sphere

The standard diagram of genus one of the three-sphere has the surface and the circles of its
straightened copy, but its basepoint is not that of the diagram of genus zero.  So no stabilisation
datum of the diagram of genus zero is placed in it.

## Main results

* `FloerTheory.NaturalitySystem.cliffordBase_inclusion_basepoint_ne`: the two basepoints differ.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis StabilisationExample

namespace FloerTheory.NaturalitySystem

/-- The basepoint of the standard torus is not the basepoint of the sphere of genus zero. -/
theorem cliffordBase_inclusion_basepoint_ne :
    cliffordBase.inclusion cliffordBase.basepoint ≠ base.inclusion base.basepoint := by
  intro h
  have h2 := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    (x : EuclideanSpace ℝ (Fin 4)) 2) h
  change (torusEmbed (AngleTorus.mk 1 1) : EuclideanSpace ℝ (Fin 4)) 2 =
    SphereDiagram.planeVec 0 2 at h2
  rw [coe_torusEmbed, SphereDiagram.planeVec_two] at h2
  simp at h2

end FloerTheory.NaturalitySystem
