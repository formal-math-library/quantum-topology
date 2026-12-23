import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Mathlib.Tactic.Have

/-!
# Translating a lower circle in a band

A lower circle has band coordinates off any closed set that it misses.  A straight segment of a
disc in it can be made to have its right hand side at positive heights.  For almost every small
height the translate of the circle is transverse to given curves, so that it can replace the
circle, and it is reached through disjoint circles.
-/

open Set Function Filter Topology MeasureTheory Metric

open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.BP

open FloerAnalysis.Isotopy (IsBand)

/-- Band coordinates with the heights negated. -/
theorem isBand_flip {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {G : ℝ × ℝ → S} (hG : IsBand G) : IsBand fun p => G (p.1, -p.2) := by
  let A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
  have hA : ∀ p, A p = (p.1, -p.2) := fun p => by simp [A]
  refine ⟨hG.contMDiff.comp (contDiff_fst.prodMk contDiff_snd.neg).contMDiff,
    fun s t => hG.periodic s (-t), fun p hp => ?_, fun p q hp hq h => ?_⟩
  · have hd : Bijective (fderiv ℝ (A : ℝ × ℝ → ℝ × ℝ) p) := by
      rw [A.fderiv]
      exact A.bijective
    have h1 := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => A.contDiff.contMDiff y)
      (x := p) (by rw [mfderiv_eq_fderiv]; exact hd)
    have h2 := IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S h1
      (hG.isLocalDiffeomorphAt (A p) (by rw [hA]; simpa using hp))
    rwa [show (G ∘ (A : ℝ × ℝ → ℝ × ℝ)) = fun p => G (p.1, -p.2) from funext fun p => by
      simp [hA]] at h2
  · obtain ⟨h1, k, hk⟩ := hG.injective (p.1, -p.2) (q.1, -q.2) (by simpa using hp)
      (by simpa using hq) h
    exact ⟨neg_injective h1, k, hk⟩

end FurtherProofs.DInvariant.FloerAnalysis.BP

end
