import Canon.Lemmas.SimplicialComplex.OrderedSimplexFace
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SimplicialCells
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.OrderSign

/-!
# Incidence numbers of simplices: two versions that agree

A proof in the library uses the incidence number `Canon.simplexIncidence r s` of a facet `r` in a
simplex `s` whose vertices are listed in increasing order. The official signs
`Geometry.SimplicialComplex.Orientation.orderSigns` compare any orientation of a complex with the
order of its vertices: the sign `ε` of a simplex and the sign `μ` of a facet in a simplex. The
incidence number is their product, for every orientation.

## Main results

In the namespace `Published3.Links.SimplexIncidence`:

* `simplexIncidence_eq_mul`: the incidence number is `ε` times `μ`.
* `orderSigns_eq_mul`: the sign `μ` is `ε` times the incidence number.
-/

namespace Published3.Links.SimplexIncidence

open Geometry SimplicialComplex Orientation

/-- The sum that defines the official sign of a facet. -/
private theorem sum_eq_mul {V : Type} [LinearOrder V] {n : ℕ} {s r : Finset V}
    (hs : s.card = n + 2) (hr : r.card = n + 1) (ε : ℤ)
    [∀ i, Decidable (r ⊆ s ∧ s.orderEmbOfFin hs i ∉ r)] :
    (∑ i : Fin (n + 2), if r ⊆ s ∧ s.orderEmbOfFin hs i ∉ r then (-1) ^ (i : ℕ) * ε else 0) =
      ε * Canon.simplexIncidence r s := by
  rw [Canon.simplexIncidence_eq_sum hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (r ⊆ s ∧ s.orderEmbOfFin hs i ∉ r) ↔ s.erase (s.orderEmbOfFin hs i) = r := by
    constructor
    · rintro ⟨h1, h2⟩
      refine (Finset.eq_of_subset_of_card_le (fun v hv => Finset.mem_erase.2
        ⟨fun h => h2 (by rwa [← h]), h1 hv⟩) ?_).symm
      rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem _ _ _), hs, hr]
      omega
    · rintro h
      rw [← h]
      exact ⟨Finset.erase_subset _ _, by simp⟩
  by_cases hi : s.erase (s.orderEmbOfFin hs i) = r
  · rw [if_pos hi, if_pos (h.2 hi), mul_comm]
  · rw [if_neg hi, if_neg fun h' => hi (h.1 h'), mul_zero]

variable {E : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E}
  [LinearOrder K.vertices] {n : ℕ}

/-- The official sign of a facet in an oriented simplex is the sign of the simplex times the
incidence number. -/
theorem orderSigns_eq_mul (ω : K.Orientation (n + 1)) (s : K.Simplices (n + 1))
    (r : K.Simplices n) :
    (orderSigns ω).2 s r = (orderSigns ω).1 s * Canon.simplexIncidence r.1 s.1 :=
  sum_eq_mul s.2.2 r.2.2 _

/-- **Incidence numbers.** For every orientation of the complex the incidence number of a simplex in
a simplex of one dimension more is the product of the two official signs. -/
theorem simplexIncidence_eq_mul (ω : K.Orientation (n + 1)) (s : K.Simplices (n + 1))
    (r : K.Simplices n) :
    Canon.simplexIncidence r.1 s.1 = (orderSigns ω).1 s * (orderSigns ω).2 s r := by
  have h : (orderSigns ω).1 s * (orderSigns ω).1 s = 1 := by
    rcases ω.toFun_eq_one_or _ (Simplices.isOrderedFace_orderEmbOfFin s) with h | h <;>
      exact (congrArg₂ (· * ·) h h).trans (by norm_num)
  rw [orderSigns_eq_mul, ← mul_assoc, h, one_mul]

end Published3.Links.SimplexIncidence
