/-
The feed of the arrows in the triangles and the feed of a combinatorial triangulation.
-/
import Canon.FareySet.SignedAdjacency
import Canon.Lemmas.FareySet.SignedAdjacencyCorners
import Canon.Skein.Cluster.Ensemble.Surface

/-!
# The feed of the arrows in the triangles

`CombinatorialTriangulation.fockGoncharovFeed` is the feed of Fock and Goncharov for `SL_m` on the
nodes off the boundary, for a triangulation given by the table of its triangles.  For `m = 2` it is
`FurtherTheory.triangleFeed` of every ideal triangulation on a Farey set over the table.

## Main results

* `FurtherTheory.fgArrowCount_two`: the arrows for `m = 2`.
* `FurtherTheory.triangleFeed_apply_eq_fockGoncharovFeed`: the comparison.
-/

namespace FurtherTheory

open FareySet FareySet.IdealTriangulation CombinatorialTriangulation

/-- The middle of the side from the vertex `k` to the vertex `k + 1` of a triangle. -/
def sideMiddle (k : Fin 3) : SubdivisionPoint 2 :=
  ⟨(![1, 0, 1] k, ![1, 1, 0] k), by revert k; decide⟩

/-- For `m = 2` every arrow leads from the middle of a side to that of the side before it. -/
theorem eq_sideMiddle_of_arrow (p q : SubdivisionPoint 2) (k : Fin 3)
    (h : p.coord k = q.coord k + 1 ∧ q.coord (k + 1) = p.coord (k + 1) + 1 ∧
      p.coord (k + 2) = q.coord (k + 2) ∧ p.coord (k + 2) ≠ 0) :
    p = sideMiddle (k + 2) ∧ q = sideMiddle (k + 1) := by
  revert h p q
  revert k
  decide +kernel

/-- For `m = 2` an arrow leads from the middle of every side to that of the side before it. -/
theorem arrow_sideMiddle (k : Fin 3) :
    (sideMiddle (k + 2)).coord k = (sideMiddle (k + 1)).coord k + 1 ∧
      (sideMiddle (k + 1)).coord (k + 1) = (sideMiddle (k + 2)).coord (k + 1) + 1 ∧
      (sideMiddle (k + 2)).coord (k + 2) = (sideMiddle (k + 1)).coord (k + 2) ∧
      (sideMiddle (k + 2)).coord (k + 2) ≠ 0 := by
  revert k
  decide +kernel

variable (Δ : CombinatorialTriangulation)

/-- The middle of a side is the node on the edge below it, if this edge is interior. -/
theorem pointLabel_sideMiddle (f : Δ.Face) (k : Fin 3) : Δ.pointLabel 2 f (sideMiddle k) =
    if h : Δ.IsInteriorEdge (Δ.side f k) then some (.inl (⟨Δ.side f k, h⟩, 0)) else none := by
  have hs : Δ.pointLabel 2 f (sideMiddle k) = Δ.sidePoint 2 f k 1 := by
    fin_cases k <;> rfl
  rw [hs]
  unfold CombinatorialTriangulation.sidePoint
  dsimp only
  by_cases hi : Δ.IsInteriorEdge (Δ.side f k)
  · rw [dif_pos hi, dif_pos ⟨hi, by split_ifs <;> omega, by split_ifs <;> omega⟩]
    simp
  · rw [dif_neg hi, dif_neg fun h => hi h.1]

variable [DecidableEq Δ.Face]

/-- The middle of a side is the node on an interior edge exactly when the side lies on the edge. -/
theorem any_pointLabel_sideMiddle {e : Δ.Edge} (he : Δ.IsInteriorEdge e) (f : Δ.Face) (k : Fin 3) :
    ((Δ.pointLabel 2 f (sideMiddle k)).any (· == .inl (⟨e, he⟩, 0)) = true) ↔
      Δ.side f k = e := by
  rw [pointLabel_sideMiddle]
  split_ifs with h
  · have : (((⟨Δ.side f k, h⟩, 0) : {e // Δ.IsInteriorEdge e} × Fin 1) == (⟨e, he⟩, 0)) = true ↔
        Δ.side f k = e := by
      rw [beq_iff_eq]
      simp
    exact this
  · simp only [Option.any_none, Bool.false_eq_true, false_iff]
    rintro rfl
    exact h he

/-- For `m = 2` the arrows between two interior edges are the corners between them. -/
theorem fgArrowCount_two {i j : Δ.Edge} (hi : Δ.IsInteriorEdge i) (hj : Δ.IsInteriorEdge j) :
    Δ.fgArrowCount 2 (.inl (⟨i, hi⟩, 0)) (.inl (⟨j, hj⟩, 0)) =
      ∑ f, ∑ k : Fin 3, if Δ.side f (k + 1) = i ∧ Δ.side f k = j then 1 else 0 := by
  unfold CombinatorialTriangulation.fgArrowCount
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm,
    ← Equiv.sum_comp (Equiv.addRight (2 : Fin 3))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : k + 2 + 1 = k ∧ k + 2 + 2 = k + 1 := by revert k; decide
  have h0 := arrow_sideMiddle (k + 2)
  have key := fun (p q : SubdivisionPoint 2) => eq_sideMiddle_of_arrow p q (k + 2)
  rw [hk.1, hk.2] at h0 key
  simp only [Equiv.coe_addRight, hk]
  rw [Finset.sum_eq_single (sideMiddle (k + 1)), Finset.sum_eq_single (sideMiddle k)]
  · simp only [any_pointLabel_sideMiddle]
    exact if_congr ⟨fun h => h.2.2.2.2, fun h => ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, h⟩⟩ rfl rfl
  · exact fun q _ hq => if_neg fun h => hq (key _ q ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩).2
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun p _ hp => Finset.sum_eq_zero fun q _ =>
      if_neg fun h => hp (key p q ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩).1
  · exact fun h => absurd (Finset.mem_univ _) h

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E}

/-- Off the boundary the feed of the arrows in the triangles of an ideal triangulation is the feed
for `m = 2` of the table of its triangles. -/
theorem triangleFeed_apply_eq_fockGoncharovFeed {T : FareySet.IdealTriangulation G p cusp Δ.Edge}
    (h : LiesOver G T.label Δ.side) {i j : Δ.Edge} (hi : Δ.IsInteriorEdge i)
    (hj : Δ.IsInteriorEdge j) :
    (triangleFeed T).ε i j =
      (Δ.fockGoncharovFeed 2).ε (.inl (⟨i, hi⟩, 0)) (.inl (⟨j, hj⟩, 0)) := by
  show T.adjacency i j = (Δ.fgArrowCount 2 _ _ : ℤ) - Δ.fgArrowCount 2 _ _
  rw [fgArrowCount_two, fgArrowCount_two, ← neg_neg (T.adjacency i j), ← h.skewAdjacency_eq]
  simp only [Surface.skewAdjacency, Matrix.of_apply, Finset.sum_sub_distrib]
  push_cast
  have e : ∀ (f : Δ.Face) (k : Fin 3) (a b : Δ.Edge), (Δ.side f k = a ∧ Δ.side f (k + 1) = b) ↔
      (Δ.side f (k + 1) = b ∧ Δ.side f k = a) := fun _ _ _ _ => and_comm
  simp only [e]
  ring

end FurtherTheory
