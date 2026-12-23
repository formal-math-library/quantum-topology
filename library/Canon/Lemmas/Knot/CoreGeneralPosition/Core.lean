/-
A link is moved off the core of a tube by a diffeomorphism of the manifold.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Tubes are local diffeomorphisms

* `Knot.Tube.isLocalDiffeomorphAt_self`: each parametrization of a tube is a local diffeomorphism.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- Each parametrization of a tube is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_self (T : Tube L) (i : Fin n) (p : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i) p :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun _ => (T.contMDiff_self i).contMDiffAt)
    (T.mfderiv_self_bijective i p)

end Knot.Tube

end
