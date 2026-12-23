import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Lemmas.Links2.Proofs.FlatTorus.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Torus.SurfaceCycle
import Canon.Published2.FlatTorus.SquareCycle

/-!
# The square as a cycle of the torus

The proofs and the official library cut the unit square along its diagonal and take the difference
of the two triangles as a singular chain of the torus `ℝ² / ℤ²`. The identity map between the two
tori carries the one chain to the other.

## Main results

* `Published2.Links.FlatTorus.otherChainEquiv_squareCycle`: the two chains agree.
-/

open AlgebraicTopology

namespace Published2.Links.FlatTorus

/-- The difference of the two triangles of the square in the proofs, carried to the official torus
by the identity map, is the official square cycle. -/
theorem otherChainEquiv_squareCycle :
    otherChainEquiv (Manifold.FlatTorus 2) 2 Published2.FlatTorus.squareCycle =
      Canon.pushChain ⟨diffeomorph 2, (diffeomorph 2).continuous⟩ 2
        Canon.FlatTorus.squareCycle := by
  have key (v : Fin 3 → Fin 2 → ℝ) (P Q R : EuclideanSpace ℝ (Fin 2))
      (h : ∀ i, ![P, Q, R] i = WithLp.toLp 2 (v i)) :
      SingularSimplex.tri ⟨Manifold.FlatTorus.proj, Manifold.FlatTorus.continuous_proj⟩ P Q R =
        SingularSimplex.ofMap
          ((⟨diffeomorph 2, (diffeomorph 2).continuous⟩ : C(_, Manifold.FlatTorus 2)).comp
            (Canon.FiniteGauge.TorusCover.torusSimplex v)) := by
    refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => funext fun i => ?_)
    refine congrArg (fun r : ℝ => (r : UnitAddCircle)) ?_
    change (∑ j, t j • ![P, Q, R] j) i = ∑ j, t j * v j i
    simp only [h, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Published2.FlatTorus.squareCycle, Canon.FlatTorus.squareCycle, map_sub, map_sub,
    Canon.pushChain_toChain, Canon.pushChain_toChain,
    key Canon.FlatTorus.lowerCorners _ _ _ fun i => by fin_cases i <;> rfl,
    key Canon.FlatTorus.upperCorners _ _ _ fun i => by fin_cases i <;> rfl,
    otherChainEquiv_single_ofMap, otherChainEquiv_single_ofMap, one_smul, one_smul]

end Published2.Links.FlatTorus
