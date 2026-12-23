/-
The exponents of the shears of a trivalent ribbon graph and its exchange matrix.
-/
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXStates.States
import Canon.Published2.ClusterEnsemble.Projection
import Canon.Published2.TrivalentRibbonGraph.ExchangeMatrix

/-!
# The exponents of shears and the exchange matrix

In the proofs of duality the coordinate of an edge of a trivalent ribbon graph is pulled back to a
monomial in the coordinates of the edges next to it.  The exponents of these monomials form the
official exchange matrix of the graph, and the shears are the official projection for integers.

## Main results

* `Published2.Links.TrivalentRibbonGraph.shearVec_eq`: the exponent for one edge.
* `Published2.Links.TrivalentRibbonGraph.stateShift_eq`: the exponent for a product.
* `Published2.Links.TrivalentRibbonGraph.shear_eq`: the shears.
-/

open ConjectureProofs.FGDuality.IXStates
open Published2.TrivalentRibbonGraph (exchangeMatrix)

namespace Published2.Links.TrivalentRibbonGraph

variable {E : Type*} [DecidableEq E] (Γ : FockGoncharov.TrivalentRibbonGraph E)

/-- The exponent `shearVec Γ e` agrees with the row of the edge `e` in the official exchange matrix
`Published2.TrivalentRibbonGraph.exchangeMatrix` for every edge of every trivalent ribbon graph. -/
theorem shearVec_eq (e : E) : shearVec Γ e = exchangeMatrix Γ e := by
  have h : ∀ d, Γ.rot.symm d = Γ.rot (Γ.rot d) := fun d =>
    Γ.rot.symm_apply_eq.2 (Γ.rot_rot_rot d).symm
  funext f
  simp only [shearVec, exchangeMatrix, Matrix.of_apply, Fintype.sum_bool, h, Pi.sub_apply,
    Pi.add_apply, Pi.single_apply, @eq_comm _ f]
  ring

/-- The exponent `stateShift Γ n` of a product agrees with the product of the row `n` and the
official exchange matrix `Published2.TrivalentRibbonGraph.exchangeMatrix` for every finite graph. -/
theorem stateShift_eq [Fintype E] (n : E → ℕ) :
    stateShift Γ n = Matrix.vecMul (fun e => (n e : ℤ)) (exchangeMatrix Γ) := by
  funext f
  simp [stateShift, shearVec_eq, Matrix.vecMul, dotProduct, Finset.sum_apply]

/-- The shear `ConjectureProofs.FGDuality.shear Γ a` of integers `a` at the edges agrees with the
official projection `Published2.ClusterEnsemble.projection` for the exchange matrix of the graph and
the group of the integers, for every edge of every finite graph. -/
theorem shear_eq [Fintype E] (a : E → ℤ) (e : E) : ConjectureProofs.FGDuality.shear Γ a e =
    (Published2.ClusterEnsemble.projection (exchangeMatrix Γ)
      (fun f => Multiplicative.ofAdd (a f)) e).toAdd := by
  rw [← pairing_shearVec, shearVec_eq, ConjectureProofs.FGDuality.pairing,
    Published2.ClusterEnsemble.projection, toAdd_prod]
  simp [mul_comm]

end Published2.Links.TrivalentRibbonGraph
