/-
Flat connections over the two-sphere with three cone points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FlatSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.FlatTwisted
import Canon.Lemmas.FurtherProofs.WebHomology.TurnoverBundle

/-!
# Flat connections over the two-sphere with three cone points

The two-sphere with three cone points is the quotient of the sphere by pairs of signs, so it has a
flat twisted bundle.  All twisted bundles are isomorphic.

## Main result

* `FurtherProofs.WebHomology.Turnover.exists_isFlat`
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.WebHomology.Turnover

open Orbifold Orbifold.OrbifoldSpace TightWeb

/-- **Twisted bundles** over the two-sphere with three cone points have flat connections. -/
theorem exists_isFlat {TS : MetricFrame (𝓡 2) Turnover 2} {G : QuaternionBundle TS}
    (hG : ∀ z : ℝ × Turnover, (lift z.2 : Cover (𝓡 2) Turnover) ∉ regular →
      G.cylinder.IsTwistedAt z) : ∃ a, G.IsFlat a := by
  let _ := action
  obtain ⟨S, G₀, hS, hG₀, h0⟩ :=
    isFiniteQuotient_map.exists_isTwistedAt_of_curvature_eq_zero (I := 𝓡 2) TS
  have h1 : TS.cylinder.IsPositive S.cylinder (.refl (ℝ × Turnover)) := hS.symm.cylinder_refl
  obtain ⟨m, hm, h2⟩ := exists_isCovered G.cylinder G₀.cylinder (j := .refl (ℝ × Turnover)) rfl h1
    hG fun p hp => (hG₀ p.2 hp).cylinder p.1
  obtain ⟨B, b, h3, -⟩ := QuaternionBundle.exists_isBundleMap (h1.restrOpen _) hm h2
  exact ⟨_, h3.isFlat_slice (QuaternionBundle.curvature_cylinder_eq_zero h0) (t := 0)
    fun x => ⟨mem_univ _, by simp⟩⟩

end FurtherProofs.WebHomology.Turnover
