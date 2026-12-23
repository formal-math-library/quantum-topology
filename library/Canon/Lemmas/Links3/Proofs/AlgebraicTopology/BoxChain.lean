import Canon.Lemmas.AlgebraicTopology.BoxChain
import Canon.Published3.Topology.KuhnChain

/-!
# The chain of the unit cube

The sum `AlgebraicTopology.boxChain g` of the signed simplices of the unit cube, read through a map
`g` of Euclidean space, is the official chain `Published3.kuhnChain` of the restriction of `g` to
the cube.

## Main result

* `Published3.Links.BoxChain.boxChain_eq_kuhnChain`
-/

namespace Published3.Links.BoxChain

/-- The unit cube in Euclidean space. -/
def cubeMap (d : ℕ) : C(Fin d → unitInterval, EuclideanSpace ℝ (Fin d)) where
  toFun x := WithLp.toLp 2 fun i => x i
  continuous_toFun := by fun_prop

/-- **The chain of the unit cube**, read through a map of Euclidean space, is the official chain of
the restriction of the map to the cube. -/
theorem boxChain_eq_kuhnChain {Y : Type} [TopologicalSpace Y] {d : ℕ}
    (g : C(EuclideanSpace ℝ (Fin d), Y)) :
    AlgebraicTopology.boxChain g = kuhnChain ℤ (g.comp (cubeMap d)) := by
  refine Finset.sum_congr rfl fun π _ => ?_
  have h : SingularSimplex.affine (Manifold.FlatTorus.cubeVertex π) =
      (cubeMap d).comp (kuhnMap π) := by
    ext t i
    rw [Manifold.FlatTorus.affine_apply_coord]
    refine Finset.sum_congr rfl fun k _ => congrArg (t k * ·) ?_
    simp [Manifold.FlatTorus.cubeVertex_apply, kuhnVertex, Fin.lt_def]
  rw [AlgebraicTopology.affineChain, Finsupp.smul_single, smul_eq_mul, mul_one,
    SingularSimplex.affineSimplex, h]
  rfl

end Published3.Links.BoxChain
