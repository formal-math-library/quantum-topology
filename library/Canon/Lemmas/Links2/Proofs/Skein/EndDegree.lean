/-
The numbers of ends of a stated tangle, and its ends on a boundary edge with a given state.
-/
import Canon.Lemmas.Skein.EdgeStateSum
import Canon.Lemmas.Skein.MullerMonomials.Grading
import Canon.Skein.LeadingTerm

/-!
# The ends of a tangle over a set and its ends on a boundary edge

The degree `Skein.StatedTangle.endDegree C T` of a tangle counts its ends over each set of a family
`C`. For a stated tangle in a thickened surface and the family of the boundary edges of the surface,
the number `Skein.StatedTangle.numEndsOn T b l` counts the ends on the edge `b` with the state `l`,
and the difference of these numbers for the two states is the degree
`Skein.StatedTangle.edgeDegree T b` along the edge.

## Main results

* `endCount_eq_sum_card`: the number of ends over a set is the number of connected components of the
  points of the ends over it, summed over the labels.
* `endDegree_eq_numEndsOn`: for a boundary edge it is the number of the ends with the state `+` and
  of those with the state `-`.
* `endDegree_eq_edgeDegree`: for a tangle all of whose states are `+` it is the degree along the
  edge.
-/

open scoped Manifold ContDiff
open Set

namespace Published2.Links.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [T2Space S]
  {X : Set S}

/-- The number of the ends of a tangle over a set `C` is the number of the connected components of
the set of the points over `C` of the ends with a given label, summed over the labels. -/
theorem endCount_eq_sum_card {L : Type*} [Fintype L] (T : Skein.StatedTangle I X L) (C : Set S) :
    T.endCount C = ∑ l, Nat.card (ConnectedComponents ↥(T.1.2 l ∩ Prod.fst ⁻¹' C)) := by
  classical
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  have hl : ∀ l, Nat.card (ConnectedComponents ↥(T.1.2 l ∩ Prod.fst ⁻¹' C)) =
      ∑ e : Fin m × Bool, if σ e.1 e.2 = l ∧ (a e.1 (Skein.endParam e.2, 0)).1 ∈ C then 1 else 0 :=
    fun l => by
      rw [he, h.card_connectedComponents_bandEnds σ l C, Nat.card_eq_fintype_card,
        Fintype.card_subtype, Finset.card_filter]
  simp only [T.endCount_eq h hB, hl, Skein.paramEndCount]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]

variable [IsManifold I ∞ S]

/-- **The ends on a boundary edge.** For the family of the boundary edges of a surface, the degree
of a stated tangle is on each edge the number of its ends on this edge with the state `+` plus the
number of those with the state `-`. -/
theorem endDegree_eq_numEndsOn (T : Skein.StatedSurfaceTangle I S)
    (b : ConnectedComponents (I.boundary S)) :
    T.endDegree (fun b => Subtype.val '' (ConnectedComponents.mk ⁻¹' {b})) b =
      T.numEndsOn b 1 + T.numEndsOn b (-1) :=
  (endCount_eq_sum_card T _).trans (Fintype.sum_eq_add 1 (-1) (by decide) fun l hl =>
    absurd (Int.units_eq_one_or l) (not_or.2 hl))

/-- For a stated tangle all of whose ends have the state `+`, the number of its ends on a boundary
edge is its degree along this edge. -/
theorem endDegree_eq_edgeDegree (T : Skein.StatedSurfaceTangle I S) (hT : T.1.2 (-1) = ∅)
    (b : ConnectedComponents (I.boundary S)) :
    (T.endDegree (fun b => Subtype.val '' (ConnectedComponents.mk ⁻¹' {b})) b : ℤ) =
      T.edgeDegree b := by
  have h : T.numEndsOn b (-1) = 0 := by
    unfold Skein.StatedTangle.numEndsOn
    rw [hT, empty_inter]
    exact @Nat.card_of_isEmpty _ (Quot.instIsEmpty)
  rw [endDegree_eq_numEndsOn, Skein.StatedTangle.edgeDegree, h, add_zero, Nat.cast_zero, sub_zero]

end Published2.Links.Skein
