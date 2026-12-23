/-
Lagrangian subspaces under diffeomorphisms.
-/
import Canon.Lemmas.Bordism.IntersectionFormDiffeomorph
import Canon.Lemmas.CGP.CylinderLagrangian
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.RealLagrangian

/-!
# Lagrangian subspaces under diffeomorphisms

An orientation-preserving diffeomorphism of closed oriented surfaces carries Lagrangian subspaces
of the first real cohomology to Lagrangian subspaces.

## Main results

* `Published2.DecoratedSurface.isLagrangianB_comap`
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB

namespace Published2.DecoratedSurface

/-- If `f` is an orientation-preserving diffeomorphism from `S` onto `S'` and `L` is a Lagrangian
subspace for `S`, the classes of `S'` whose pull-back along `f` lies in `L` form a Lagrangian
subspace for `S'`. -/
theorem isLagrangianB_comap {S S' : ClosedOrientedManifold 2}
    (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier) (hf : S.orientation.Preserves S'.orientation f)
    {L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)} (hL : S.IsLagrangianB L) :
    S'.IsLagrangianB (L.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)) := by
  obtain ⟨β, hβ, hiso, hmax⟩ := hL
  obtain ⟨β', hβ'⟩ := FarTopology.ConformalBlocks.exists_isCupPairing_real_one S'
  have h := hβ.apply_map_map hβ' f hf
  refine ⟨β', hβ', fun a ha b hb => (h a b).symm.trans (hiso _ ha _ hb),
    fun L' hL' hiso' a ha => ?_⟩
  refine hmax (L'.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)) (fun x hx => ?_) ?_
    ⟨a, ha, rfl⟩
  · obtain ⟨y, rfl⟩ := CGP.surjective_map_of_leftInverse ⟨f, f.continuous⟩
      ⟨f.symm, f.symm.continuous⟩ f.symm_apply_apply x
    exact ⟨y, hL' hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (h x y).trans (hiso' x hx y hy)

end Published2.DecoratedSurface
