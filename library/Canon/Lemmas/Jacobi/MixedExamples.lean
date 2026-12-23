import Canon.Jacobi.MixedDiagram
import Canon.Jacobi.Operations
import Mathlib.Tactic.FinCases

/-!
# Small mixed diagrams

Mixed tangle Jacobi diagrams on a skeleton with one interval or one circle, and with one label:
the strut with one end on the interval and one labelled end, the tripod with one foot on the
interval and two labelled feet, the strut with both ends on the interval and with both ends on
the circle, and the tripod with its three feet on the circle. An open diagram all of whose legs
are labelled is a mixed diagram on any skeleton.
-/

namespace Jacobi

namespace MixedDiagram

/-- The strut as an open diagram: one edge joining two univalent vertices. -/
def strutGraph : OpenDiagram Empty (Fin 2) where
  pair := Equiv.swap (Sum.inr 0) (Sum.inr 1)
  pair_pair := by decide
  pair_ne := by decide
  linked_leg := fun v => v.elim

/-- The tripod as an open diagram: one trivalent vertex joined to three univalent vertices. -/
def tripodGraph : OpenDiagram (Fin 1) (Fin 3) where
  toDiagram := Diagram.tripod
  linked_leg := fun v =>
    ⟨0, Relation.ReflTransGen.single ⟨Sum.inl (v, 0), rfl, by
      rw [Subsingleton.elim v 0]
      rfl⟩⟩

/-- The strut with the end `0` on the interval of the skeleton and the end `1` labelled. -/
def chord : MixedDiagram Unit Empty Unit Empty (Fin 2) where
  toOpenDiagram := strutGraph
  place := ![Sum.inl (Sum.inl ()), Sum.inr ()]
  alongInterval := fun _ => [0]
  alongCircle := fun c => c.elim
  nodup_alongInterval := fun _ => List.nodup_singleton _
  nodup_alongCircle := fun c => c.elim
  mem_alongInterval_iff := fun i l => by
    fin_cases l <;> simp
  mem_alongCircle_iff := fun c => c.elim

/-- The tripod with the foot `0` on the interval of the skeleton and the feet `1`, `2`
labelled. -/
def tripod : MixedDiagram Unit Empty Unit (Fin 1) (Fin 3) where
  toOpenDiagram := tripodGraph
  place := ![Sum.inl (Sum.inl ()), Sum.inr (), Sum.inr ()]
  alongInterval := fun _ => [0]
  alongCircle := fun c => c.elim
  nodup_alongInterval := fun _ => List.nodup_singleton _
  nodup_alongCircle := fun c => c.elim
  mem_alongInterval_iff := fun i l => by
    fin_cases l <;> simp
  mem_alongCircle_iff := fun c => c.elim

/-- The strut with both ends on the interval of the skeleton, the end `0` before the end `1`,
on a skeleton without labels: a chord on an interval. -/
def intervalChord : MixedDiagram Unit Empty Empty Empty (Fin 2) where
  toOpenDiagram := strutGraph
  place := fun _ => Sum.inl (Sum.inl ())
  alongInterval := fun _ => [0, 1]
  alongCircle := fun c => c.elim
  nodup_alongInterval := fun _ => by decide
  nodup_alongCircle := fun c => c.elim
  mem_alongInterval_iff := fun i l => by
    fin_cases l <;> simp
  mem_alongCircle_iff := fun c => c.elim

/-- The strut with both ends on the circle of the skeleton, on a skeleton without labels: a
chord on a circle. -/
def circleChord : MixedDiagram Empty Unit Empty Empty (Fin 2) where
  toOpenDiagram := strutGraph
  place := fun _ => Sum.inl (Sum.inr ())
  alongInterval := fun i => i.elim
  alongCircle := fun _ => ([0, 1] : List (Fin 2))
  nodup_alongInterval := fun i => i.elim
  nodup_alongCircle := fun _ => Cycle.nodup_coe_iff.mpr (by decide)
  mem_alongInterval_iff := fun i => i.elim
  mem_alongCircle_iff := fun c l => by
    rw [Cycle.mem_coe_iff]
    fin_cases l <;> simp

/-- The tripod with its three feet on the circle of the skeleton, met in the cyclic order given
by the list `order`. -/
def circleTripod (order : List (Fin 3)) (hnd : order.Nodup) (hall : ∀ l, l ∈ order) :
    MixedDiagram Empty Unit Empty (Fin 1) (Fin 3) where
  toOpenDiagram := tripodGraph
  place := fun _ => Sum.inl (Sum.inr ())
  alongInterval := fun i => i.elim
  alongCircle := fun _ => (order : Cycle (Fin 3))
  nodup_alongInterval := fun i => i.elim
  nodup_alongCircle := fun _ => Cycle.nodup_coe_iff.mpr hnd
  mem_alongInterval_iff := fun i => i.elim
  mem_alongCircle_iff := fun c l => by
    rw [Cycle.mem_coe_iff]
    exact ⟨fun _ => rfl, fun _ => hall l⟩

/-- An open diagram all of whose univalent vertices carry labels is a mixed diagram on any
skeleton: no vertex lies on the skeleton. -/
def ofLabels {I C Y V L : Type*} (Γ : OpenDiagram V L) (f : L → Y) :
    MixedDiagram I C Y V L where
  toOpenDiagram := Γ
  place := fun l => Sum.inr (f l)
  alongInterval := fun _ => []
  alongCircle := fun _ => Cycle.nil
  nodup_alongInterval := fun _ => List.nodup_nil
  nodup_alongCircle := fun _ => Cycle.nodup_nil
  mem_alongInterval_iff := fun i l => by simp
  mem_alongCircle_iff := fun c l => by simp

end MixedDiagram

end Jacobi
