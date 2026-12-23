/-
Closed oriented surfaces have Lagrangian subspaces.
-/
import Canon.Bordism.Extended
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.RealLagrangian
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite

/-!
# Every closed oriented surface is the surface of an extended surface

A subspace which is maximal among those on which a bilinear form vanishes is Lagrangian, and on a
space of finite dimension there is one.

## Main results

* `Published2.ExtendedSurface.exists_isLagrangianB`
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB

namespace Published2.ExtendedSurface

/-- Every closed oriented surface has a Lagrangian subspace. -/
theorem exists_isLagrangianB (M : ClosedOrientedManifold 2) :
    ∃ L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1), M.IsLagrangianB L := by
  obtain ⟨β, hβ⟩ := FarTopology.ConformalBlocks.exists_isCupPairing_real_one M
  have : FiniteDimensional ℝ (singularCohomologyB ℝ M.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  obtain ⟨L, hL, hmax⟩ := wellFounded_gt.has_min
    {L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1) | ∀ a ∈ L, ∀ b ∈ L, β a b = 0}
    ⟨⊥, fun a ha b _ => by rw [(Submodule.mem_bot ℝ).1 ha, map_zero, LinearMap.zero_apply]⟩
  refine ⟨L, β, hβ, hL, fun L' h h' => ?_⟩
  by_contra hne
  exact hmax L' h' (lt_of_le_not_ge h hne)

end Published2.ExtendedSurface
