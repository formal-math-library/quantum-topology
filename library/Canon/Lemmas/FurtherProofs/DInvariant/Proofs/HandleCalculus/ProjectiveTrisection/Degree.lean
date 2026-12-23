import Canon.Lemmas.Kirby.ProjectivePlane
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Have

/-!
# Degree minus one is no degree of a self-map of the projective plane

A continuous map of the plane to itself multiplies the class of square one by a number `c`, so
the square on the image of a fundamental cycle is multiplied by `c²`.  If at one point, alone in
its fibre, the map reversed the orientation, that image would be the negative of the cycle.
-/

open scoped Manifold ContDiff Topology

open CategoryTheory Opposite Set Function Module

noncomputable section

namespace FurtherProofs.DInvariant.HandleCalculus.ProjectivePlane

open Kirby Kirby.ProjectivePlane

/-- The projective plane is connected. -/
theorem connectedSpace : ConnectedSpace ProjectivePlane := by
  have : ConnectedSpace { v : Fin 3 → ℂ // v ≠ 0 } := Subtype.connectedSpace
    (isConnected_compl_singleton_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank (R := ℝ) (by
        rw [Module.finrank_pi_fintype]
        simp [Complex.finrank_real_complex])) 0)
  exact surjective_mk.connectedSpace continuous_mk

end FurtherProofs.DInvariant.HandleCalculus.ProjectivePlane

end
