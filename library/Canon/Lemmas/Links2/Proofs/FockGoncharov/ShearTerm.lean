import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXStates.Frames
import Canon.Published2.ClusterEnsemble.Projection
import Canon.Published2.TrivalentRibbonGraph.ExchangeMatrix

/-!
# The monomials of the projection from the `A`-space to the `X`-space

For a trivalent ribbon graph the proofs write the `X`-coordinate of an edge as a quotient of
products of the `A`-coordinates of the four edges next to it.  It is the coordinate of the official
projection of the cluster ensemble with the exchange matrix of the graph.

## Main result

* `Published2.Links.FockGoncharov.shearTerm_eq_projection`
-/

namespace Published2.Links.FockGoncharov

open Published2.TrivalentRibbonGraph

/-- **Projections.**  For every finite trivalent ribbon graph, every family of non-zero
`A`-coordinates in a field and every edge, the monomial of the proofs is the coordinate of the
official projection to the `X`-space. -/
theorem shearTerm_eq_projection {E : Type*} [Fintype E] [DecidableEq E]
    (Γ : FockGoncharov.TrivalentRibbonGraph E) {K : Type*} [Field K] {a : E → K}
    (ha : ∀ e, a e ≠ 0) (e : E) :
    ConjectureProofs.FGDuality.IXStates.shearTerm Γ a e =
      ClusterEnsemble.projection (exchangeMatrix Γ) a e := by
  have h (n : E) : ∏ f, a f ^ (if n = f then 1 else 0 : ℤ) = a n := by
    rw [Finset.prod_eq_single n (by simp +contextual [eq_comm]) (by simp)]
    simp
  have hs (d : E × Bool) : Γ.rot.symm d = Γ.rot (Γ.rot d) := by
    rw [Equiv.symm_apply_eq, Γ.rot_rot_rot]
  simp only [ConjectureProofs.FGDuality.IXStates.shearTerm, ClusterEnsemble.projection,
    exchangeMatrix, Matrix.of_apply, Fintype.sum_bool, zpow_add₀ (ha _), zpow_sub₀ (ha _),
    Finset.prod_mul_distrib, Finset.prod_div_distrib, h, hs]
  ring

end Published2.Links.FockGoncharov
