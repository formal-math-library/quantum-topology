import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.ListedEuler
import Canon.Topology.PiecewiseLinear.Shadow.StateSum

/-!
# The Euler characteristic of listed triangles

The proofs compute the Euler characteristic `χ` of distinct triangles given by a list and write it
as the natural number `LowDimensionalTopology.listedEuler` that codes the pair of `χ` and `-χ`, negative
numbers cut off to zero. Here `χ` is the official Euler characteristic
`Geometry.SimplicialComplex.eulerChar` of every finite complex that triangulates the space of the
triangles.
-/

open Geometry LowDimensionalTopology

namespace Published2.Links.Triangles

/-- **The Euler characteristic of listed triangles.** For a list of distinct triangles, each given
by its three labels in increasing order, the number `listedEuler` of the proofs codes the official
Euler characteristic of every finite complex with the same space. -/
theorem listedEuler_eq {K : ℕ × List (List ℕ)}
    (hK : ∀ u ∈ K.2, u.Pairwise (· < ·) ∧ u.length = 3 ∧ ∀ w ∈ u, w ≤ K.1) (hnd : K.2.Nodup)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : SimplicialComplex ℝ E)
    (hT : T.faces.Finite) (e : T.space ≃ₜ Manifold3.tetrahedraSpace K) :
    listedEuler K = Nat.pair T.eulerChar.toNat (-T.eulerChar).toNat := by
  obtain ⟨-, -, hχ⟩ := T.exists_isHomologyFinite_and_eulerCharacteristic_space hT
  have h : T.eulerChar = ((List.range (K.1 + 1)).filter (hasLabel K.2)).length + K.2.length -
      ((edgePairs K.1 K.2).length : ℤ) := by
    rw [← eulerCharacteristic_listed hK hnd,
      ← AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph e, hχ]
    exact (finsum_set_coe_eq_finsum_mem (f := fun s : Finset E ↦ (-1 : ℤ) ^ (s.card + 1))
      T.faces).trans (finsum_mem_eq_finite_toFinset_sum _ hT)
  rw [h, listedEuler, Nat.pair_eq_pair]
  omega

end Published2.Links.Triangles
