import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry

/-!
# Moves lift to free stabilisations

A move of a pointed diagram that respects a finite set of further points lifts to the free
stabilisations at one of these points and at its image: the disc is chosen small enough to miss
the isotopy, the pair of pants or the point of the connected sum, and the two new circles are
carried along.  Since the free stabilisation does not depend on the disc, chains of moves lift to
chains of moves between the free stabilisations in any discs.
-/

open Set Function Metric Topology Filter

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP

/-- A biholomorphism preserves orientation. -/
theorem isOrientationPreservingOn_biholomorphism {S S' : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [TopologicalSpace S'] [ChartedSpace ℂ S']
    (e : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S') : IsOrientationPreservingOn e univ := fun x _ =>
  det_mfderiv_pos_of_complex (e.contMDiff.mdifferentiable (by simp) x)
    (e.mfderivToContinuousLinearEquiv (by simp) x).injective

end FurtherProofs.DInvariant.FloerAnalysis.BP
