import Canon.DefectTQFT.TrivialRT.Ribbonisation
import Canon.Lemmas.FurtherTheory.TrivialRT.LineStates

/-!
# The ends of the edges of lines in a ribbonisation

The tail and the head of an edge of a line are those of the state sums.

## Main results

* `FurtherTheory.EulerRT.vertex_eq_lineEnd`: this.
-/

universe u

open Finset DefectTQFT DefectTQFT.GraphChoices DefectTQFT.Ribbonisation

noncomputable section

namespace FurtherTheory.EulerRT

variable {k : Type u} [Field k] {K : StratifiedComplex (trivialRTLabel k) 0} (e : LineCell K)

theorem isHead_vertex : IsHead e (vertex e 1) := by
  refine ⟨orderEmbOfFin_mem _ _ _, ?_⟩
  by_cases ho : K.orient e.cell = 1
  · refine iff_of_true (fun w hw => ?_) ho
    obtain ⟨i, rfl⟩ : w ∈ Set.range (e.cell.orderEmbOfFin e.card_eq) := by
      rw [range_orderEmbOfFin]; exact hw
    refine (e.cell.orderEmbOfFin e.card_eq).monotone ?_
    rw [if_pos ho]
    exact Fin.le_last i
  · refine iff_of_false (fun h => ?_) ho
    have h' := h _ (orderEmbOfFin_mem e.cell e.card_eq (Fin.last 1))
    rw [vertex, if_neg ho, (e.cell.orderEmbOfFin e.card_eq).le_iff_le] at h'
    exact absurd h' (by decide)

theorem vertex_injective : Function.Injective (vertex e) := fun s t h => by
  have h' := (e.cell.orderEmbOfFin e.card_eq).injective h
  split_ifs at h'
  · exact h'
  · exact Fin.rev_injective h'

theorem vertex_mem (s : Fin 2) : vertex e s ∈ e.cell :=
  orderEmbOfFin_mem _ _ _

theorem vertex_one : vertex e 1 = head e :=
  (eq_head_or_tail e (vertex_mem e 1)).resolve_right fun h =>
    not_isHead_tail e (h ▸ isHead_vertex e)

theorem vertex_zero : vertex e 0 = tail e :=
  (eq_head_or_tail e (vertex_mem e 0)).resolve_left fun h =>
    absurd (vertex_injective e (h.trans (vertex_one e).symm)) (by decide)

theorem vertex_eq_lineEnd (s : Fin 2) : vertex e s = lineEnd e s := by
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  exacts [vertex_zero e, vertex_one e]

theorem exists_vertex_eq {v : ℕ} (hv : v ∈ e.cell) : ∃ s, vertex e s = v :=
  (exists_lineEnd_eq e hv).imp fun s h => (vertex_eq_lineEnd e s).trans h

end FurtherTheory.EulerRT
