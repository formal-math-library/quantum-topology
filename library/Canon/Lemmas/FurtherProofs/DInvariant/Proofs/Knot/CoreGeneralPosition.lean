import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Topology.Sheaves.Presheaf

/-!
# General position of a link and a knot

In an oriented 3-manifold a link is moved off a knot with a tube by an orientation preserving
diffeomorphism: the two halves of the knot are pushed off the link by an isotopy and the end of
the isotopy is inverted.

## Main results

* `FurtherProofs.DInvariant.Knot.Tube.isLocalDiffeomorphAt_self`: a tube is a local
  diffeomorphism. -/

noncomputable section

open Set

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.Knot.Tube

open _root_.Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- Each parametrization of a tube is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_self (T : Tube L) (i : Fin n) (p : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i) p :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun _ => (T.contMDiff_self i).contMDiffAt)
    (T.mfderiv_self_bijective i p)

end FurtherProofs.DInvariant.Knot.Tube

end
