/-
Existence and uniqueness of the canonical homology orientation of a closed oriented 3-manifold.
-/
import Canon.Lemmas.Links2.Proofs.HomologyOrientation.Canonical

/-!
# The canonical homology orientation exists and is unique

Every closed oriented smooth 3-manifold, connected or not, has exactly one canonical homology
orientation, and any one basis of `H_0` and of `H_1`, followed by the Poincaré dual bases of `H_2`
and `H_3`, determines it.

## Main results

* `Manifold.existsUnique_isCanonicalHomologyOrientation`: existence and uniqueness.
* `Manifold.isCanonicalHomologyOrientation_iff_isPositive`: any one basis with Poincaré dual halves
  decides which homology orientation is the canonical one.
-/

noncomputable section

open AlgebraicTopology Module
open scoped Manifold ContDiff

namespace Manifold

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- Every closed oriented smooth 3-manifold, with any number of components, has exactly one
canonical homology orientation. -/
theorem existsUnique_isCanonicalHomologyOrientation (o : Orientation (𝓡 3) M) :
    ∃! ωM : AlgebraicTopology.HomologyOrientation M, IsCanonicalHomologyOrientation o ωM := by
  have := Published2.Links.HomologyOrientation.finiteDimensional_totalRealHomology o.toOther
  obtain ⟨η, hη⟩ := Canon.exists_isCanonicalHomologyOrientation o.toOther
  have hω := (Published2.Links.HomologyOrientation.isCanonicalHomologyOrientation_iff _ η).1 hη
  rw [Orientation.ofOther_toOther] at hω
  refine ⟨_, hω, fun ω' hω' => ?_⟩
  obtain ⟨k, h, hh⟩ := hω.2.2.2.1
  exact (hω'.2.2.2.2 k h hh).unique (hω.2.2.2.2 k h hh)

/-- A basis of `H_0(M; ℝ)` and a basis of `H_1(M; ℝ)`, however chosen, followed by the Poincaré
dual bases of `H_2(M; ℝ)` and `H_3(M; ℝ)`, determine the canonical homology orientation. -/
theorem isCanonicalHomologyOrientation_iff_isPositive {o : Orientation (𝓡 3) M}
    {ωM : AlgebraicTopology.HomologyOrientation M} {k : ℕ → ℕ}
    {h : ∀ i, Basis (Fin (k i)) ℝ ((singularChainComplexB ℝ M).homology i)}
    (hh : IsCanonicalHomologyOrientation.IsSelfDualBasis o h) :
    IsCanonicalHomologyOrientation o ωM ↔ ωM.IsPositive h := by
  refine ⟨fun hω => hω.2.2.2.2 k h hh, fun hω => ?_⟩
  obtain ⟨ω', hω', -⟩ := existsUnique_isCanonicalHomologyOrientation o
  rwa [hω.unique (hω'.2.2.2.2 k h hh)]

end Manifold
