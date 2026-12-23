/-
The open invariants of the fixed maps without a closed part.
-/
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.MarkedGraphs
import Canon.Lemmas.GromovWitten.FixedMaps.BraneIntegral
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.FixedIntegral

/-!
# Invariants of the maps without a closed part

The stable maps to the resolved conifold with boundary on the brane of a torus knot that the circle
fixes have no closed part in three cases: one disc, one disc whose centre is marked, and two discs
with a node at their centres.  These are the maps of genus `0` and degree `0` with `h` boundary
circles and `n` marked points for `h + n ≤ 2`, and there is one for all windings.

## Main definitions

* `GromovWitten.FixedMaps.bareNormalClass`: the Euler class of its virtual normal bundle.

## Main results

* `GromovWitten.FixedMaps.openInvariant_eq_bareNormalClass`: the open invariant.
-/

open Finset GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {h P Q : ℕ}

/-- The Euler class of the **virtual normal bundle** at a fixed map without a closed part: `h` discs
with the windings `μ` and `n` marked points, for `h + n ≤ 2`.  Every disc `D` has the part
`H⁰(D, u^*TX) - H¹(D, u^*TX)`, whose Euler class is the inverse of `discClass`.  For two discs the
smoothing of the node is added, and the tangent space of `X` there is subtracted.  For a disc
without special point the vector fields that move its centre are subtracted. -/
def bareNormalClass (P Q : ℕ) (μ : Fin h → ℕ) (n : ℕ) : ℂ :=
  (if h = 2 then (∑ j, 1 / (μ j : ℂ)) / ∏ l, braneWeights P Q 1 l else 1) /
    ((if h + n = 1 then ∑ j, 1 / (μ j : ℂ) else 1) * ∏ j, discClass P Q (μ j) 1)

/-- The **open invariant of the fixed map without a closed part** is the product of the classes over
the Euler class of the virtual normal bundle and the number of the automorphisms. -/
theorem openInvariant_eq_bareNormalClass (hPQ : 0 < P + Q) {μ : Fin h → ℕ}
    (hμ : ∀ j, 0 < μ j) (h0 : 0 < h) (γ : List (Fin 2 → ℚ)) (hn : h + γ.length ≤ 2) :
    (openInvariant P Q 0 0 μ γ : ℂ) = (γ.map fun c => (c 0 : ℂ)).prod /
      (bareNormalClass P Q μ γ.length * ∏ j, (μ j : ℂ)) := by
  have h1 : (openInvariant P Q 0 0 μ γ : ℂ) = _ :=
    (existsUnique_ratCast_eq_fixedIntegral P Q 0 0 μ γ).choose_spec.1
  have h2 (j) : 1 / (μ j : ℂ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.2 (hμ j).ne')
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  rw [h1, fixedIntegral_eq hPQ one_ne_zero hμ,
    FurtherTheory.TorusKnotBrane.closedGraphSum_degree_zero_disc, bareNormalClass, List.map_map,
    List.map_map]
  rcases γ with _ | ⟨c, _ | _⟩
  · obtain rfl | rfl : h = 0 ∨ h = 1 := by simp at hn; omega
    · rw [List.map_nil, Multiset.coe_nil, vertex_zero_one]
      simp
      ring
    · have h3 : ∏ l, braneWeights P Q 1 l = (tangentWeights P Q 0 0 : ℂ) * tangentWeights P Q 0 1 *
          tangentWeights P Q 0 2 := by
        simp [braneWeights, tangentWeights, Fin.prod_univ_three]
      rw [List.map_nil, Multiset.coe_nil, vertex_zero_two _ h2, h3]
      simp
      rw [div_div_eq_mul_div]
      ring
  · obtain rfl : h = 0 := by simp at hn; omega
    simp [markedVertexContribution]
    rw [div_eq_mul_inv (c 0 : ℂ), mul_inv, inv_inv]
    ring
  · simp at hn
    omega

end GromovWitten.FixedMaps
