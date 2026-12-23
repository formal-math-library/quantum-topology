import Canon.Lemmas.Links2.Proofs.BorderedKnot.CrossingOneInput
import Canon.Published2.BorderedKnot.IdempotentState

/-!
# States and crossings in a window of a slice

Some proofs look at a run of points of a slice only.  They describe a state by the list of the
occupied intervals next to these points and compute with such lists.

## Main results

* `Published2.Links.BorderedKnot.isCloseEnough_iff_isClose`: the test for states that are close.
* `Published2.Links.BorderedKnot.positiveCrossing_op_eq_oneInput`: the operations of a positive
  crossing with one input.
-/

namespace Published2.Links.BorderedKnot

open Published2.BorderedKnot _root_.BorderedKnot DDWindow SliceState

variable {m k : ℕ}

/-- The number of occupied intervals from `t` on, counted by their places in the state. -/
theorem countFrom_eq_card (x : IdemState m k) (t : ℕ) :
    countFrom x.1 t = (Finset.univ.filter fun i => t ≤ x.1.orderEmbOfFin x.card i).card := by
  conv_lhs => rw [countFrom, ← x.1.map_orderEmbOfFin_univ x.card, Finset.filter_map,
    Finset.card_map]
  rfl

/-- No occupied interval of `x` is more than one step to the right of the interval of `y` with the
same number, if and only if the counts of the intervals from a place on compare. -/
theorem forall_orderEmbOfFin_le_iff (x y : IdemState m k) :
    (∀ i, x.1.orderEmbOfFin x.card i ≤ y.1.orderEmbOfFin y.card i + 1) ↔
      ∀ a, countFrom x.1 (a + 1) ≤ countFrom y.1 a := by
  simp only [countFrom_eq_card, Nat.cast_le]
  refine ⟨fun h a => Finset.card_le_card fun i hi => ?_, fun h i => ?_⟩
  · have := h i
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, by omega⟩
  · by_contra! hi
    have h1 : Finset.Ici i ⊆ Finset.univ.filter fun j =>
        y.1.orderEmbOfFin y.card i + 1 + 1 ≤ x.1.orderEmbOfFin x.card j := fun j hj => by
      have := (x.1.orderEmbOfFin x.card).monotone (Finset.mem_Ici.1 hj)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
    have h2 : (Finset.univ.filter fun j =>
        y.1.orderEmbOfFin y.card i + 1 ≤ y.1.orderEmbOfFin y.card j) ⊆ Finset.Ioi i := fun j hj =>
      Finset.mem_Ioi.2 ((y.1.orderEmbOfFin y.card).lt_iff_lt.1 (Finset.mem_filter.1 hj).2)
    have h3 := (Finset.card_le_card h1).trans ((h _).trans (Finset.card_le_card h2))
    rw [← Finset.Ici_erase, Finset.card_erase_of_mem (Finset.mem_Ici.2 le_rfl)] at h3
    have := Finset.card_pos.2 ⟨i, Finset.mem_Ici.2 le_rfl⟩
    omega

/-- **Close states in a window.**  Two states that agree outside a window are close enough if and
only if the test on the lists of their occupied intervals in the window says so. -/
theorem isCloseEnough_iff_isClose {o w : ℕ} {x y : IdemState m k} (h : SameOutside o w x.1 y.1) :
    IsCloseEnough x y ↔ isClose w (bitsAt o w x.1) (bitsAt o w y.1) = true := by
  rw [← h.close_iff, Close, forall_and, ← forall_orderEmbOfFin_le_iff,
    ← forall_orderEmbOfFin_le_iff, ← forall_and]
  exact forall_congr' fun i => by rw [abs_le]; omega

/-- **The operation of a positive crossing with one input** in a window that contains the whole
line: for every input `a` that fits the generators `X` and `Y`, the coefficient of `Y` in the value
at `X` and `a` is the sum of the pure elements whose weights and exterior generators are in the list
of `DDWindow.oneInput`. -/
theorem positiveCrossing_op_eq_oneInput {i : ℕ} {S : Finset ℕ} (X Y : CrossingState m k i)
    (a : PureElement m k S) (hl : a.left = X.upper) (hr : a.right = Y.upper) :
    (positiveCrossing m k S i).op X [a] Y =
      ((oneInput m i X.corner Y.corner (weightList a) (generatorList a)).map fun r =>
        SliceAlgebra.pureOf X.lower Y.lower (fun t => spreadWt 0 m r.1 t)
          (spreadGens 0 m r.2)).sum := by
  rw [← Kernel.oneInput_eq, positiveCrossing_op_singleton X Y a hl hr]

end Published2.Links.BorderedKnot
