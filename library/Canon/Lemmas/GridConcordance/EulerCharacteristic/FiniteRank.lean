/-
Hat grid homology of a knot has positive rank in finitely many bidegrees.
-/
import Canon.Grid.Link
import Canon.Lemmas.Grid.EulerCharacteristicKnot
import Canon.Lemmas.Grid.HatTauExists

/-!
# Finiteness of the hat grid homology of a knot

The half of the Euler characteristic computation that does not need the Burau form of the
Alexander polynomial.

## Main results

* `GridConcordance.finite_setOf_finrank_gridHomology_ne_zero`: hat grid homology of a knot has
  positive rank in finitely many bidegrees only.
-/

open scoped Manifold

namespace GridConcordance

open Grid

variable {n : ℕ} {G : Diagram n}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Hat grid homology of a diagram of a knot has positive rank in finitely many pairs of an
integer Maslov grading and an integer Alexander grading only. -/
theorem finite_setOf_finrank_gridHomology_ne_zero (hG : G.Presents K) (i : Fin n)
    (k : Type*) [CommRing k] [IsDomain k]
    {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) :
    {p : ℤ × ℤ |
      Module.finrank k (G.gridHomology k S {i} p.1 fun _ => (p.2 : ℚ)) ≠ 0}.Finite := by
  have hZ : ∀ c : G.Component, ∃ z ∈ ({i} : Finset (Fin n)), G.comp z = c :=
    fun c => ⟨i, Finset.mem_singleton_self i,
      Quotient.inductionOn c fun j => hG.comp_eq i j⟩
  have hinj : Function.Injective
      (fun p : ℤ × ℤ => (p.1, fun _ : G.Component => (p.2 : ℚ))) := by
    intro p q h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (Int.cast_injective (congrFun h2 (G.comp i)))
  refine ((G.finite_setOf_nontrivial_gridHomology k hS {i} hZ).preimage hinj.injOn).subset
    fun p hp => ?_
  by_contra hnt
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_nontrivial_iff_subsingleton] at hnt
  exact hp Module.finrank_zero_of_subsingleton

end GridConcordance
