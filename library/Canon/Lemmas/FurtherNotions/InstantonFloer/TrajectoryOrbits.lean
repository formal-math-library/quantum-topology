/-
The moduli space of unparametrised trajectories through the trajectories of the functional.
-/
import Canon.InstantonFloer.Closed.Complex
import Canon.Lemmas.FurtherNotions.InstantonFloer.Instanton

/-!
# The moduli space of trajectories

Its points are the orbits of the trajectories of index one of the perturbed functional.

## Main results

* `FurtherNotions.InstantonFloer.trajectoryOrbits_eq_image`: the moduli space as an image.
* `FurtherNotions.InstantonFloer.mem_trajectoryOrbits_iff`: the points of the moduli space.
-/

open InstantonFloer.Closed
open scoped Manifold ContDiff

namespace FurtherNotions.InstantonFloer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {d : OrientationData P π} {a b : IrreducibleCriticalClass P π}

/-- The points of the moduli space are the orbits of the trajectories of index one of the perturbed
functional from the representative of `a` to a connection of the class `b`. -/
theorem trajectoryOrbits_eq_image (d : OrientationData P π) (a b : IrreducibleCriticalClass P π) :
    trajectoryOrbits d a b = (fun p => translationOrbit p.1) '' indexOneTrajectories d a b := by
  ext O
  simp only [trajectoryOrbits, indexOneTrajectories, isInstanton_opposite_iff, Set.mem_ofPred_eq,
    Set.mem_image, Prod.exists]
  exact ⟨fun ⟨A, g, hg, h, hi, hO⟩ => ⟨A, g, ⟨hg, h, hi⟩, hO.symm⟩,
    fun ⟨A, g, ⟨hg, h, hi⟩, hO⟩ => ⟨A, g, hg, h, hi, hO.symm⟩⟩

/-- A set of paths is a point of the moduli space when it is the orbit of a trajectory of index one
of the perturbed functional. -/
theorem mem_trajectoryOrbits_iff {O : Set (ℝ → Form M)} :
    O ∈ trajectoryOrbits d a b ↔ ∃ p ∈ indexOneTrajectories d a b, translationOrbit p.1 = O := by
  rw [trajectoryOrbits_eq_image]
  rfl

end FurtherNotions.InstantonFloer
