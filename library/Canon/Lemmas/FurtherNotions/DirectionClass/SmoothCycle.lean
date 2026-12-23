/-
Integrals of top forms over smooth cycles of a closed connected manifold.
-/
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.Integral.SmoothFundamentalCycle
import Canon.Lemmas.SingularHomology.SimplexChain

/-!
# Top forms over smooth cycles

## Main results

* `FurtherNotions.DirectionClass.chainIntegral_eq_mul_integral`: on a closed connected manifold, the
  integral of a form of top degree over a smooth cycle is a multiple of its integral over the
  manifold.
-/

open AlgebraicTopology Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.DirectionClass

variable {m : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N]
  [IsManifold (𝓡 (m + 1)) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]

/-- **A top form over a smooth cycle** of a closed connected manifold: its integral is that over the
manifold, times the value on the cycle of a cocycle with value one on the fundamental class. -/
theorem chainIntegral_eq_mul_integral (o : Manifold.Orientation (𝓡 (m + 1)) N)
    {φ : singularCochain N ℤ (m + 1)} (hφ : singularCoboundary ℤ N ℤ (m + 1) φ = 0)
    (h1 : ∀ μ : singularChain N (m + 1), IsFundamentalCycle o μ →
      Finsupp.linearCombination ℤ φ μ = 1)
    {η : (x : N) → TangentSpace (𝓡 (m + 1)) x [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 (m + 1)) η) {z : SmoothSimplex (𝓡 (m + 1)) N (m + 1) →₀ ℤ}
    (hz : chainBoundary m z = 0) :
    chainIntegral (𝓡 (m + 1)) η z =
      (Finsupp.linearCombination ℤ φ (toSingularChain (m + 1) z) : ℤ) *
        Manifold.integral (𝓡 (m + 1)) o η := by
  have : IsManifold (𝓡 (m + 1)) 1 N := .of_le (n := ∞) (by simp)
  obtain ⟨z₀, hz₀, hz₀f, hint⟩ := exists_isFundamentalCycle_integral_eq o
  obtain ⟨n, w, hw⟩ := hz₀f.exists_boundary_eq_sub_zsmul (c := toSingularChain (m + 1) z) (by
    rw [singularChainBoundary_toSingularChain, hz, map_zero])
  obtain ⟨N₀, ι, V, r, hι, hV, hr, hmem, hrι⟩ := exists_smooth_retraction (n := m + 1) (M := N)
  obtain ⟨v, hv⟩ := exists_chainBoundary_eq_of_singularChainBoundary_eq hι hV hr hmem hrι
    (c := z - n • z₀) (w := w) (by rw [hw, map_sub, map_zsmul])
  have e1 : Finsupp.linearCombination ℤ φ (toSingularChain (m + 1) z) = n := by
    have e := linearCombination_singularCoboundary_eq (R := ℤ) (m + 1) φ w
    have h0 : Finsupp.linearCombination ℤ (0 : singularCochain N ℤ (m + 1 + 1)) w = 0 := by simp
    rw [hφ, h0, hw, map_sub, map_zsmul, h1 _ hz₀f, smul_eq_mul, mul_one] at e
    exact (sub_eq_zero.1 e.symm)
  have e2 := chainIntegral_chainBoundary_eq_zero_of_closed hη
    (form_eq_zero_of_finrank_lt (by simp) _) v
  rw [hv, map_sub, map_zsmul, sub_eq_zero] at e2
  rw [e2, e1, hint η hη, zsmul_eq_mul]

end FurtherNotions.DirectionClass
