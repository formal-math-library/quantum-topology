/-
The equation over the cylinder of a slice with regular trajectories.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CylinderFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Isolated
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.RegularEquation

/-!
# Cylinders of regular slices

## Main result

* `FurtherProofs.Orbifold.SliceDatum.isRegularUpTo`: if the critical connections of a slice are
  non-degenerate and its trajectories are regular, then so is the equation over the cylinder.
-/

open scoped Manifold

namespace FurtherProofs.Orbifold

/-- **The equation over the cylinder** is regular if the critical connections and the trajectories
are so. -/
theorem SliceDatum.isRegularUpTo {N : SliceDatum (𝓡 3)} [ConnectedSpace N.Slice]
    (hN : N.term.IsRegular) {d : ℤ} (hd : 0 ≤ d)
    (h : ∀ x, N.perturbation.problem.IsRegularTo {z | z.2 ∈ N.cylinder.withLimits x} d) :
    N.cylinder.IsRegularUpTo N.perturbation d := by
  have hM : N.IsMorse := ⟨‹_›, N.term.finite_criticalClass hN, hN,
    fun s t z hz L hL hF hk => h _ z hz L hL hF (hk.trans hd)⟩
  refine ⟨fun k => ?_, N.isCylindrical_family Unit, h, fun k s t => ?_⟩
  · rcases k with k | k <;> exact hM
  · rcases k with k | k <;> exact h _

end FurtherProofs.Orbifold
