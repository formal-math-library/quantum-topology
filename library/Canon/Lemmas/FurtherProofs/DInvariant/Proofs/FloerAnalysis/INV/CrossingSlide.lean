import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Tactic.FindSyntax
import Mathlib.Tactic.Have

/-!
# Crossing a lower circle

Near a point of a lower circle off the upper circles the free stabilisations of an admissible
diagram on the two sides are joined: the circle is slid over the small lower circle of the free
disc, which leaves it translated beyond the disc, the disc is pushed past the old place of the
circle, and the circle is moved back.  The translate is small, so that the diagram in between is
admissible.
-/

open Set Function Metric Topology Filter

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.INV

open _root_.FloerAnalysis

open FloerAnalysis.Isotopy (IsBand)

/-- Band coordinates with the angles moved. -/
theorem isBand_shift {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {G : ℝ × ℝ → S} (hG : IsBand G) (s : ℝ) : IsBand fun p => G (p.1 + s, p.2) := by
  set A : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + s, p.2)
  have hA : ContDiff ℝ ∞ A := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hd : ∀ p, Bijective (fderiv ℝ A p) := fun p => by
    have h : HasFDerivAt A (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := by
      have := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add_const s).prodMk
        (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
      simpa using this
    rw [h.fderiv]
    exact bijective_id
  refine ⟨hG.contMDiff.comp hA.contMDiff, fun u t => ?_, fun p hp => ?_, fun p q hp hq h => ?_⟩
  · show G (u + 2 * Real.pi + s, t) = G (u + s, t)
    rw [add_right_comm, hG.periodic]
  · exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S
      (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hA.contMDiff y)
        (by rw [mfderiv_eq_fderiv]; exact hd p)) (hG.isLocalDiffeomorphAt (A p) hp)
  · obtain ⟨h1, k, hk⟩ := hG.injective (p.1 + s, p.2) (q.1 + s, q.2) hp hq h
    exact ⟨h1, k, by simpa using hk⟩

end FurtherProofs.DInvariant.FloerAnalysis.INV

end
