/-
Products with a half-interval among the bordisms with free boundary.
-/
import Canon.CobordismProgram.FreeBoundary
import Canon.HigherFusion.GappedBoundary.BoundaryTheory.HalfInterval

/-!
# Products with a half-interval that are bordisms with free boundary

Along its free boundary a bordism with free boundary has a frame whose last vector points inward. So
the products with a half-interval among them are those in which the vector of the half-interval comes
last, and for these the frame need not be reordered.

## Main results

* `FurtherNotions.HalfInterval.isTimesHalfInterval_iff`: along the free end of a product the vector of the
  half-interval points inward anyway.
* `FurtherNotions.HalfInterval.toColoured_iff`: the triples of such a product.
-/

open Bundle CategoryTheory CobordismProgram HigherBord HigherFusion Opposite Simplicial

namespace FurtherNotions.HalfInterval

variable {n : ℕ}

/-- Putting the last coordinate last changes nothing. -/
theorem putLast_last (z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0) :
    putLast (Fin.last n) z = z := by
  have h (f : Fin (n + 1) → ℝ) :
      Fin.snoc (α := fun _ => ℝ) ((Fin.last n).removeNth f) (f (Fin.last n)) = f := by
    rw [Fin.removeNth_last, Fin.snoc_init_self]
  exact Prod.ext rfl (TotalSpace.ext rfl (heq_of_eq (congrArg (WithLp.toLp 2) (h _))))

/-- Along the free end of a product with a half-interval the vector number `i` of the frame, that of
the half-interval, points inward. -/
theorem isInwardFramed_timesHalfInterval (k i : Fin (n + 1)) (c : ℝ) {K' : Fin (n + 1) → ℕ}
    (I : ∀ i, IntSimplex (K' i) 0)
    (M : Set (GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      n 0)) :
    GraphInf.IsInwardFramed (putLast i '' timesHalfInterval k i c I M) := by
  rintro _ ⟨z, ⟨-, -, -, hv, hl, -⟩, rfl⟩ -
  exact congrArg SignType.sign (hl.trans hv.symm)

/-- A framed manifold is the product of `q` with a half-interval exactly when it has the intervals
of `q`, one step in the direction `k` and the triples of the product: the vector number `i` of its
frame then points inward along the free end. -/
theorem isTimesHalfInterval_iff {K : Fin n → SimplexCategory} {k i : Fin (n + 1)}
    {q : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌} {K' : Fin (n + 1) → ℕ}
    {I : ∀ j, IntSimplex (K' j) 0} {N : Set (GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0)} :
    IsTimesHalfInterval k i q I N ↔
      (∀ j : Fin n, K' (k.succAbove j) = (K j).len) ∧ K' k = 1 ∧
        (∀ (j : Fin n) (l : Fin (K' (k.succAbove j) + 1)) (l' : Fin ((K j).len + 1)),
          (l : ℕ) = l' →
            (I (k.succAbove j)).a l (ExtSimplex.vertex 0) =
                (q.1.1 j).a l' (ExtSimplex.vertex 0) ∧
              (I (k.succAbove j)).b l (ExtSimplex.vertex 0) =
                (q.1.1 j).b l' (ExtSimplex.vertex 0)) ∧
        ∃ c : ℝ, (I k).b 0 (ExtSimplex.vertex 0) < c ∧
          c < (I k).a (Fin.last _) (ExtSimplex.vertex 0) ∧
            N = timesHalfInterval k i c I (q.1.2 0) :=
  and_iff_right_of_imp fun ⟨_, _, _, c, _, _, h⟩ => by
    rw [h]
    exact isInwardFramed_timesHalfInterval k i c _ _

/-- A bordism with free boundary is the product of `q` with a half-interval exactly when it has the
intervals of `q` and one step in the direction `k`, and its triples are those over the half-line from
`c` on, at the height `t_k - c`, whose other components form a triple of `q`. -/
theorem toColoured_iff {K : Fin n → SimplexCategory} {K' : Fin (n + 1) → SimplexCategory}
    {k : Fin (n + 1)} {q : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    {p : (((freeBoundaryBord n).obj (1 : ℕ)).obj (op K')) _⦋0⦌} :
    IsTimesHalfInterval k (Fin.last n) q p.1.1.1 (p.1.1.2 0) ↔
      (∀ j : Fin n, (K' (k.succAbove j)).len = (K j).len) ∧ (K' k).len = 1 ∧
        (∀ (j : Fin n) (l : Fin ((K' (k.succAbove j)).len + 1)) (l' : Fin ((K j).len + 1)),
          (l : ℕ) = l' →
            (p.1.1.1 (k.succAbove j)).a l (ExtSimplex.vertex 0) =
                (q.1.1 j).a l' (ExtSimplex.vertex 0) ∧
              (p.1.1.1 (k.succAbove j)).b l (ExtSimplex.vertex 0) =
                (q.1.1 j).b l' (ExtSimplex.vertex 0)) ∧
        ∃ c : ℝ, (p.1.1.1 k).b 0 (ExtSimplex.vertex 0) < c ∧
          c < (p.1.1.1 k).a (Fin.last _) (ExtSimplex.vertex 0) ∧
          ∀ z, z ∈ p.1.1.2 0 ↔ 0 ≤ z.1.1.1 0 ∧ z.1.1.2 ∈ boxFamily p.1.1.1 ∧
            z.1.1.1 0 = z.1.1.2.1 k - c ∧ z.1.2.1 0 = z.1.2.2 k ∧
              GraphInf.lastCoord z = z.1.2.2 k ∧ dropHalfInterval k z ∈ q.1.2 0 := by
  have h (c : ℝ) : timesHalfInterval k (Fin.last n) c p.1.1.1 (q.1.2 0) =
      {z | 0 ≤ z.1.1.1 0 ∧ z.1.1.2 ∈ boxFamily p.1.1.1 ∧ z.1.1.1 0 = z.1.1.2.1 k - c ∧
        z.1.2.1 0 = z.1.2.2 k ∧
          GraphInf.lastCoord z = z.1.2.2 k ∧ dropHalfInterval k z ∈ q.1.2 0} := by
    simp only [timesHalfInterval, putLast_last]
  rw [isTimesHalfInterval_iff]
  simp only [h, Set.ext_iff, Set.mem_ofPred_eq]

end FurtherNotions.HalfInterval
