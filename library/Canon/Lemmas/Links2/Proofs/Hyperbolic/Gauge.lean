/-
The gauge action on multiplicative cochains is the gauge transformation of link variables.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Gauge
import Canon.Published3.Gauge.LatticeGaugeTransform

/-!
# Gauge transformations of multiplicative cochains

A cover of hyperbolic space that is invariant under a group has a graph: the vertices are the
indices of the sets of the cover, and the links are the pairs of indices.  Logarithms `u` on base
edges give each link a matrix `edgeHom u`, and logarithms `v` on base vertices give each vertex a
matrix `vertexMatrix v`.  The gauge action of `v` on `u` is the gauge transformation of the link
variables `edgeHom u` by the inverses of the vertex matrices, read in the coordinates of the
traceless matrices.

## Main results

* `Published2.Links.CochainGauge.gauge_eq`: for all values, in coordinates.
* `Published2.Links.CochainGauge.eventually_edgeHom_gauge`: for small values, as an equality of link
  variables.
-/

noncomputable section

open Filter Canon Canon.CoreCover
open scoped MatrixGroups Topology

namespace Published2.Links.CochainGauge

variable {V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- The link variables of the graph of the indices of a cover after the gauge transformation by the
inverses of the vertex matrices of `v`. -/
def transformed {ι : Type*} {g : ι → SL(2, ℂ)} {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ}
    (v : baseTuples Γ g h c r 0 → Sl2) (u : baseTuples Γ g h c r 1 → Sl2) :
    (Γ × V) × (Γ × V) → SL(2, ℂ) :=
  Published3.latticeGaugeTransform Prod.fst Prod.snd (fun x => (vertexMatrix v x)⁻¹)
    fun e => edgeHom u (FreeGroup.of e)

variable {ι : Type*} {g : ι → SL(2, ℂ)} {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ}

/-- The gauge action on multiplicative cochains is the gauge transformation of the link variables,
in the coordinates of the traceless matrices.  This holds for all values at the vertices and
edges. -/
theorem gauge_eq (v : baseTuples Γ g h c r 0 → Sl2) (u : baseTuples Γ g h c r 1 → Sl2)
    (s : baseTuples Γ g h c r 1) :
    gauge v u s = Sl2.ofMatrix (transformed v u (s.1 0, s.1 1)).1 := by
  rw [transformed, Published3.latticeGaugeTransform, inv_inv]
  rfl

/-- For small values at the vertices and edges the link variables of the transformed cochain are the
gauge transformation of the link variables, on all links whose two sets meet. -/
theorem eventually_edgeHom_gauge [Fintype (baseTuples Γ g h c r 0)]
    [Fintype (baseTuples Γ g h c r 1)] :
    ∀ᶠ x : (baseTuples Γ g h c r 0 → Sl2) × (baseTuples Γ g h c r 1 → Sl2) in 𝓝 0,
      ∀ p q, Meets g h c r ![p, q] →
        edgeHom (gauge x.1 x.2) (FreeGroup.of (p, q)) = transformed x.1 x.2 (p, q) := by
  filter_upwards [CoreCover.eventually_edgeHom_gauge] with x hx p q hpq
  rw [hx.2 p q hpq, transformed, Published3.latticeGaugeTransform, inv_inv]

end Published2.Links.CochainGauge
