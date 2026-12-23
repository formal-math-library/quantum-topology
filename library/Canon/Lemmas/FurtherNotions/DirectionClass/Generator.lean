/-
The generator of the second cohomology of the two-sphere exists.
-/
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.FurtherNotions.DirectionClass.Basic
import Canon.Lemmas.SingularCohomology.KroneckerTwo
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.SingularHomology.SphereHomology

/-!
# The generator of the second cohomology of the sphere

## Main results

* `FurtherNotions.DirectionClass.exists_isSphereGenerator`.
-/

open AlgebraicTopology Manifold Module

noncomputable section

namespace FurtherNotions.DirectionClass

/-- The second cohomology of the two-sphere has a class with value one on the fundamental class. -/
theorem exists_isSphereGenerator : ∃ μ, IsSphereGenerator μ := by
  obtain ⟨e⟩ := nonempty_singularHomology_sphere_linearEquiv (R := ℤ)
    (ModuleCat.of ℤ (ULift.{0} ℤ)) two_ne_zero
  have hz := isFundamentalCycle_sphereTriangulation 2
  set z := (sphereTriangulationOrientation 2).singularChain
  have hz0 : singularChainBoundary S2 2 z = 0 := hz.boundary_eq_zero
  have hS : PathConnectedSpace S2 := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
      zero_le_one)
  let h := cycleClass ℤ (singularChainComplexB ℤ S2) 2
    ((singularChainLinearEquivFinsupp ℤ S2 2).symm z)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m * (e h).down = 1 := by
    obtain ⟨x, hx, hx1⟩ := exists_cycleClass ℤ 2 (e.symm ⟨1⟩)
    have hb : singularChainBoundary S2 2 (singularChainLinearEquivFinsupp ℤ S2 2 x) = 0 := by
      refine (LinearMap.congr_fun
        (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := S2) 1) x).trans ?_
      rw [isCycle_succ_iff] at hx
      exact (congrArg (singularChainLinearEquivFinsupp ℤ S2 1) hx).trans (map_zero _)
    obtain ⟨m, w, hw⟩ := hz.exists_boundary_eq_sub_zsmul hb
    have h1 := (cycleClass_symm_eq_iff _ (m • z) hb
      (by rw [map_zsmul, hz0, smul_zero])).2 ⟨w, hw⟩
    have h2 := (cycleClass_smul ℤ 2 m _
      (isCycle_singularChainLinearEquivFinsupp_symm z hz0)).symm.trans
        ((congrArg _ ((singularChainLinearEquivFinsupp ℤ S2 2).symm.map_smul m z).symm).trans
          (h1.symm.trans ((congrArg _ (LinearEquiv.symm_apply_apply _ x)).trans hx1)))
    exact ⟨m, congrArg ULift.down ((e.map_smul m h).symm.trans ((congrArg e h2).trans
      (e.apply_symm_apply ⟨1⟩)))⟩
  obtain ⟨μ, hμ⟩ := (singularCohomologyB.kronecker_two_bijective ℤ S2 ℤ
    (subsingleton_singularHomology_sphere one_ne_zero (by norm_num))).2
      (m • (ULift.moduleEquiv.toLinearMap ∘ₗ e.toLinearMap))
  refine ⟨μ, fun ζ hζ => ?_⟩
  rw [(cycleClass_symm_eq_iff _ _ hζ.boundary_eq_zero hz0).2 (hz.exists_boundary_eq_sub hζ), hμ]
  exact hm

end FurtherNotions.DirectionClass
