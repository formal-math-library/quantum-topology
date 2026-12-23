/-
Smoothly embedded circles in the torus and in the plane.
-/
import Canon.Lemmas.Manifold.CircleInclusion
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.PointTubularMaps
import Canon.Lemmas.Torus.MeridianMaximal

/-!
# Smoothly embedded circles in the torus and in the plane

* `Published2.Heegaard.isSmoothEmbedding_longitude`: the longitudes of the torus.
* `Published2.Heegaard.isSmoothEmbedding_circle_add`: the unit circle about a point of the plane.
* `Published2.Heegaard.inner_mfderiv_circle_add`: its tangent vectors are orthogonal to the radius.
-/

open scoped Manifold ContDiff

namespace Published2.Heegaard

attribute [local instance] finrank_real_complex_fact'

/-- The longitudes of the torus are smoothly embedded. -/
theorem isSmoothEmbedding_longitude (c : Circle) :
    Manifold.IsSmoothEmbedding (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞ (fun z : Circle => (c, z)) := by
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun z => ?_,
    isEmbedding_prodMkRight c⟩
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt (by fun_prop)
    (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
    (chartAt _ z) (chartAt _ (c, z)) (mem_chart_source _ _) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _) fun u hu => ?_
  refine Prod.ext ?_ ?_
  · have : (chartAt (EuclideanSpace ℝ (Fin 1)) c) c = 0 :=
      Manifold.PointTubularMaps.stereographic'_neg_self (show Metric.sphere (0 : ℂ) 1 from c)
    simpa using this
  · simpa using (chartAt (EuclideanSpace ℝ (Fin 1)) z).right_inv (by simpa using hu)

/-- The unit circle about `c` has the differentials of the unit circle about `0`. -/
theorem hasMFDerivAt_circle_add (c : ℂ) (z : Circle) :
    HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ) + c) z
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z) := by
  have h : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z :=
    (contMDiff_coe_sphere (E := ℂ) (m := 1)).mdifferentiableAt one_ne_zero
  exact ((hasFDerivAt_id (𝕜 := ℝ) (z : ℂ)).add_const c).hasMFDerivAt.comp z h.hasMFDerivAt

/-- The unit circle about a point of the plane is smoothly embedded. -/
theorem isSmoothEmbedding_circle_add (c : ℂ) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ) + c) := by
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) ?_ ?_ fun z => ?_
  · exact (contDiff_id.add contDiff_const).contMDiff.comp (contMDiff_coe_sphere (E := ℂ))
  · exact fun z w h => Circle.ext (add_right_cancel h)
  · rw [(hasMFDerivAt_circle_add c z).mfderiv]
    exact HigherBord.injective_mfderiv_circle_coe z

/-- The tangent vectors of the unit circle about `c` are orthogonal to the radius. -/
theorem inner_mfderiv_circle_add (c : ℂ) (z : Circle) (u : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ (z : ℂ)
      (show ℂ from mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ) + c) z u) = 0 := by
  rw [(hasMFDerivAt_circle_add c z).mfderiv]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1
    ((range_mvfderiv_subtypeVal (E := ℂ) (n := 1) z).le ⟨u, rfl⟩)

end Published2.Heegaard
