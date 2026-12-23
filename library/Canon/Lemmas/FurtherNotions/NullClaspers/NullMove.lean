/-
Invariants of null-type zero and null moves.
-/
import Canon.Lemmas.Combinatorics.SubsetSums
import Canon.Lemmas.StatementNotions.NullType.TwistedNull
import Canon.FurtherNotions.LoopFiniteType

/-!
# Null-type zero

A null move is surgery on one null Y-graph.  It does not change the invariants of null-type `0`.

## Main results

* `FurtherNotions.IsLoopFiniteType.eq_of_isNullSurgeryResult`
-/

open scoped Manifold ContDiff

namespace FurtherNotions

variable {ι V : Type*} [AddCommGroup V] {M : ι → Type*} [∀ x, TopologicalSpace (M x)]
  [∀ x, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M x)] [∀ x, IsManifold (𝓡 3) ∞ (M x)]
  {o : ∀ x, Manifold.Orientation (𝓡 3) (M x)} {K : ∀ x, Knot.Link (𝓡 3) (M x) 1}

/-- **No null move changes an invariant of null-type `0`.** -/
theorem IsLoopFiniteType.eq_of_isNullSurgeryResult {f : ι → V} (hf : IsLoopFiniteType o K 0 f)
    {x z : ι} {G : Clasper.GraphClasper (o x) (K x).carrier} (hG : IsNullYGraph (K x) G)
    (hz : Clasper.IsNullSurgeryResult (K x) (fun _ : Fin 1 => G) Finset.univ (o z) (K z)) :
    f z = f x := by
  have h := hf x (fun _ => G) (fun I => if I = ∅ then x else z) (fun _ => hG)
    (fun i j hij => absurd (Subsingleton.elim (α := Fin 1) i j) hij) fun I => by
      rcases I.eq_empty_or_nonempty with rfl | hI
      · exact StatementNotions.NullType.isNullSurgeryResult_empty _
      · obtain rfl : I = Finset.univ := hI.eq_univ (α := Fin 1)
        exact hz
  have h' := (Finset.sum_finset_fin_one _).symm.trans h
  simpa [← sub_eq_add_neg, sub_eq_zero, eq_comm] using h'

end FurtherNotions
