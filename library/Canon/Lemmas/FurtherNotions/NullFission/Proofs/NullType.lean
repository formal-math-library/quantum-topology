/-
Null-type by null claspers of any shape and by null Y-graphs.
-/
import Canon.Knot.NullType
import Canon.Lemmas.FurtherNotions.LoopFiniteType
import Canon.Lemmas.FurtherNotions.NullFission.Proofs.AllClaspers

/-!
# Null-type by null claspers and by null Y-graphs

The invariants of null-type `N` are defined by surgery on null claspers of any shape or by surgery
on null Y-graphs alone.  For the knots in integral homology spheres both say the same.  In general
an invariant has null-type `N` if its linear extension vanishes on the alternating sums over
`N + 1` disjoint null claspers.

## Main results

* `StatementNotions.isNullType_iff_isLoopFiniteType`: null Y-graphs suffice.
* `StatementNotions.isNullType_iff_forall_mem_span`: null-type and the filtration by null claspers.
-/

open FurtherNotions.NullClaspers
open scoped Manifold ContDiff

namespace StatementNotions

/-- **Null Y-graphs suffice**: a function of the knots in integral homology spheres is an invariant
of null-type `N` for surgery on null claspers of any shape if and only if it is one for surgery on
null Y-graphs. -/
theorem isNullType_iff_isLoopFiniteType {V : Type*} [AddCommGroup V] {N : ℕ} {f : SpherePair → V} :
    IsNullType (fun x : SpherePair => x.1.1.orientation) (fun x => x.2) N f ↔
      FurtherNotions.IsLoopFiniteType (fun x : SpherePair => x.1.1.orientation) (fun x => x.2) N f := by
  refine ⟨fun h x G y hG => h x G y fun i => (hG i).2, fun h x G y hG hd hy => ?_⟩
  exact FurtherNotions.NullFission.sum_eq_zero_of_isNullClasper (f := f) h x.1.2 hG hd hy

/-- **Null-type and the filtration by null claspers**: a function of knots in 3-manifolds with
values in a module has null-type `N` if and only if its linear extension vanishes on the span of the
alternating sums over the surgeries on `N + 1` disjoint null claspers. -/
theorem isNullType_iff_forall_mem_span {ι V R : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {M : ι → Type*} [∀ x, TopologicalSpace (M x)]
    [∀ x, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M x)] [∀ x, IsManifold (𝓡 3) ∞ (M x)]
    {o : ∀ x, Manifold.Orientation (𝓡 3) (M x)} {K : ∀ x, Knot.Link (𝓡 3) (M x) 1} {N : ℕ}
    {f : ι → V} :
    IsNullType o K N f ↔ ∀ s ∈ Submodule.span R {s : ι →₀ R |
        ∃ (x : ι) (G : Fin (N + 1) → Clasper.GraphClasper (o x) (K x).carrier)
          (y : Finset (Fin (N + 1)) → ι), (∀ i, (G i).IsNullClasper (K x)) ∧
          Pairwise (fun i j => Disjoint (G i).carrier (G j).carrier) ∧
          (∀ I, Clasper.IsNullSurgeryResult (K x) G I (o (y I)) (K (y I))) ∧
          s = ∑ I, (-1) ^ I.card • .single (y I) 1},
      Finsupp.linearCombination R f s = 0 := by
  have hs (y : Finset (Fin (N + 1)) → ι) : Finsupp.linearCombination R f
      (∑ I, (-1) ^ I.card • .single (y I) 1) = ∑ I, (-1 : ℤ) ^ I.card • f (y I) := by
    simp_rw [map_sum, ← Int.cast_smul_eq_zsmul R]
    simp
  refine ⟨fun h s hs' => ?_, fun h x G y hG hd hy => ?_⟩
  · refine Submodule.span_induction ?_ (map_zero _) (fun a b _ _ ha hb => ?_)
      (fun r a _ ha => ?_) hs'
    · rintro _ ⟨x, G, y, hG, hd, hy, rfl⟩
      rw [hs, h x G y hG hd hy]
    · rw [map_add, ha, hb, add_zero]
    · rw [map_smul, ha, smul_zero]
  · rw [← hs]
    exact h _ (Submodule.subset_span ⟨x, G, y, hG, hd, hy, rfl⟩)

end StatementNotions
