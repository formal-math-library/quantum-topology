/-
Finite type invariants of null-type and the filtration by null-surgery.
-/
import Canon.FurtherNotions.LoopFiniteType

/-!
# Null-type and the filtration by null-surgery

The alternating sums over the surgeries on disjoint null Y-graphs span a filtration of the free
module on the pairs of a 3-manifold and a knot in it.  An invariant is of null-type `N` if its
linear extension vanishes on the step `N + 1`.

## Main definitions

* `FurtherNotions.nullFiltration R o K n`: the step `n` of the filtration.

## Main results

* `FurtherNotions.isLoopFiniteType_iff_nullFiltration`: the invariants of null-type `N`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {ι V : Type*} [AddCommGroup V] {M : ι → Type*} [∀ x, TopologicalSpace (M x)]
  [∀ x, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M x)] [∀ x, IsManifold (𝓡 3) ∞ (M x)]
  (o : ∀ x, Manifold.Orientation (𝓡 3) (M x)) (K : ∀ x, Knot.Link (𝓡 3) (M x) 1)

/-- The step `n` of the **filtration by null-surgery** of the free module on the pairs: the span of
the alternating sums over the surgeries on `n` disjoint null Y-graphs. -/
def nullFiltration (R : Type*) [CommRing R] (n : ℕ) : Submodule R (ι →₀ R) :=
  Submodule.span R {s | ∃ (x : ι) (G : Fin n → Clasper.GraphClasper (o x) (K x).carrier)
    (y : Finset (Fin n) → ι), (∀ i, IsNullYGraph (K x) (G i)) ∧
      Pairwise (fun i j => Disjoint (G i).carrier (G j).carrier) ∧
      (∀ I, Clasper.IsNullSurgeryResult (K x) G I (o (y I)) (K (y I))) ∧
      s = ∑ I : Finset (Fin n), (-1 : R) ^ I.card • Finsupp.single (y I) 1}

variable {o K}

/-- **Null-type through the filtration**: a function of the pairs with values in a module is a
finite type invariant of null-type `N` if and only if its linear extension vanishes on the step
`N + 1` of the filtration by null-surgery. -/
theorem isLoopFiniteType_iff_nullFiltration {R : Type*} [CommRing R] [Module R V] {N : ℕ}
    {f : ι → V} : IsLoopFiniteType o K N f ↔
      nullFiltration o K R (N + 1) ≤ LinearMap.ker (Finsupp.linearCombination R f) := by
  have key (y : Finset (Fin (N + 1)) → ι) : Finsupp.linearCombination R f
      (∑ I : Finset (Fin (N + 1)), (-1 : R) ^ I.card • Finsupp.single (y I) 1) =
        ∑ I : Finset (Fin (N + 1)), (-1 : ℤ) ^ I.card • f (y I) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_smul, Finsupp.linearCombination_single, one_smul]
    rcases Nat.even_or_odd I.card with h | h <;> simp [h.neg_one_pow]
  rw [nullFiltration, Submodule.span_le]
  constructor
  · rintro h _ ⟨x, G, y, hG, hd, hy, rfl⟩
    exact (key y).trans (h x G y hG hd hy)
  · intro h x G y hG hd hy
    exact (key y).symm.trans (h ⟨x, G, y, hG, hd, hy, rfl⟩)

end FurtherNotions

end
