import Canon.Lemmas.FusionTheory.Vacuum

/-!
# The weight of a fusion vertex

At a fusion vertex with the legs `a` and `b` and the root `c` the basis weighted by
`√(d_a d_b / d_c)` differs by this factor from the normalised splittings.

## Main definitions

* `LatticeConjectures.Modular.fusionVertexWeight`: the weight `√(d_a d_b / d_c)`.
-/

namespace LatticeConjectures.Modular

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The weight `√(d_a d_b / d_c)` of a fusion vertex with the labels `(a, b, c)`. -/
noncomputable def fusionVertexWeight (y : M × M × M) : ℝ :=
  √(T.qdim y.1 * T.qdim y.2.1 / T.qdim y.2.2)

end LatticeConjectures.Modular
