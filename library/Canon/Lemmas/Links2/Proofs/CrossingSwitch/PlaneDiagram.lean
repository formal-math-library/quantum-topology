/-
Changing crossings of a plane diagram.
-/
import Canon.Lemmas.Diagram.CrossingChange
import Canon.Published2.CrossingSwitch

/-!
# Changing crossings of a plane diagram

The diagrams with crossings changed in the proofs (`Diagram.PlaneDiagram.switch`) are the official
ones.
-/

namespace Published2.Links.CrossingSwitch

/-- **The two diagrams with the crossings at the points of `S` changed are the same**, for every
plane diagram and every set `S`. -/
theorem switch_eq {n : ℕ} (D : Diagram.PlaneDiagram n) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    D.switch S = CrossingSwitch.switch D S :=
  Diagram.PlaneDiagram.ext (fun _ _ => rfl) fun i s => by
    have h : D.IsOver i s → ∃ j t, D i s = D j t ∧ ¬ Diagram.SameParam i j s t := D.isOver_crossing
    rw [D.switch_isOver_iff, D.apply_mem_crossings_iff]
    change _ ↔ D i s ∈ S ∧ D.mirror.IsOver i s ∨ D i s ∉ S ∧ D.IsOver i s
    rw [D.mirror_over_iff]
    generalize (∃ j t, D i s = D j t ∧ ¬ Diagram.SameParam i j s t) = C at h ⊢
    tauto

end Published2.Links.CrossingSwitch
