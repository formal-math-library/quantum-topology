/-
The incidence numbers of the simplices of a triangulation are signs of orientations.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Subdivision
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.OrderSign

/-!
# Incidence numbers of simplices

The proof on the invariance of the torsion uses the sign `SpineCalculus.incidence T p q` of the
simplex `p` in the boundary of the simplex `q`, both with their vertices in increasing order.  The
official signs `(ε_o, μ_o)` of `Geometry.SimplicialComplex.Orientation.orderSigns` compare an
orientation with the order: `ε_o(q)` on `q` and `μ_o(p)` on its face `p`.

* `Published3.Links.orderSigns_eq_incidence_mul`: `μ_o(p)` is the incidence of `p` with `q` times
  `ε_o(q)`.
* `Published3.Links.incidence_eq_orderSigns`: the incidence is `μ_o(p)` when `q` has the
  orientation of its order.
-/

open Finset SpineCalculus Geometry.SimplicialComplex

namespace Published3.Links

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
  {K : Geometry.SimplicialComplex ℝ E} [LinearOrder K.vertices] {X : Type*} [TopologicalSpace X]
  {T : TriangulationB X} {F : Type} [Field F] {n : ℕ}

/-- **Incidence numbers are signs of orientations.**  Let the vertices of a simplicial complex `K`
in a vector space be vertices of the triangulation `T`, in the same order.  For simplices `μ` and
`κ` of `K` that are the simplices `q` and `p` of `T` and an orientation `ω` of `K`, the sign
`μ_o(κ)` is the incidence of `p` with `q` times the sign `ε_o(μ)`. -/
theorem orderSigns_eq_incidence_mul (ω : K.Orientation (n + 1))
    (φ : K.vertices ↪o Fin T.numVertices)
    {μ : K.Simplices (n + 1)} {κ : K.Simplices n} {q : T.Simplex (n + 1)} {p : T.Simplex n}
    (hq : μ.1.map φ.toEmbedding = q.1) (hp : κ.1.map φ.toEmbedding = p.1) :
    ((ω.orderSigns.2 μ κ : ℤ) : F) = incidence T p q * (ω.orderSigns.1 μ : ℤ) := by
  let v := μ.1.orderEmbOfFin μ.2.2
  have hμ : μ.1 = univ.map v.toEmbedding := (map_orderEmbOfFin_univ μ.1 μ.2.2).symm
  have hface (i : Fin (n + 2)) :
      q.1.erase (φ (v i)) = p.1 ↔ κ.1 ⊆ μ.1 ∧ v i ∉ κ.1 := by
    have hi : v i ∈ μ.1 := orderEmbOfFin_mem μ.1 μ.2.2 i
    rw [← hq, ← hp, ← RelEmbedding.coe_toEmbedding, ← map_erase, map_inj]
    refine ⟨fun h => h ▸ ⟨erase_subset _ _, notMem_erase _ _⟩, fun h => ?_⟩
    refine (eq_of_subset_of_card_le (subset_erase.2 h) ?_).symm
    rw [card_erase_of_mem hi, μ.2.2, κ.2.2]
    rfl
  have hcard (i : Fin (n + 2)) : (q.1.filter (· < φ (v i))).card = i := by
    rw [← hq, hμ, filter_map, card_map, filter_map, card_map]
    refine (congrArg card ?_).trans (Fin.card_Iio i)
    ext j
    simp
  have hreindex (f : Fin T.numVertices → F) : ∑ x ∈ q.1, f x = ∑ i, f (φ (v i)) := by
    rw [← hq, hμ, sum_map, sum_map]
    rfl
  have hsum : (incidence T p q : F) =
      ∑ i, if κ.1 ⊆ μ.1 ∧ v i ∉ κ.1 then (-1) ^ (i : ℕ) else 0 := by
    rw [incidence, hreindex]
    exact sum_congr rfl fun i _ => by simp only [hface, hcard]
  rw [hsum, sum_mul]
  simp only [Orientation.orderSigns, Orientation.orderSigns.mu, Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The incidence of a simplex with another one is the sign with which the second induces the order
of the vertices on the first, when the orientation of the second is that of the order. -/
theorem incidence_eq_orderSigns (ω : K.Orientation (n + 1))
    (φ : K.vertices ↪o Fin T.numVertices)
    {μ : K.Simplices (n + 1)} {κ : K.Simplices n} {q : T.Simplex (n + 1)} {p : T.Simplex n}
    (hq : μ.1.map φ.toEmbedding = q.1) (hp : κ.1.map φ.toEmbedding = p.1)
    (hμ : ω.orderSigns.1 μ = 1) : (incidence T p q : F) = (ω.orderSigns.2 μ κ : ℤ) := by
  rw [orderSigns_eq_incidence_mul ω φ hq hp, hμ, Int.cast_one, mul_one]

end Published3.Links
