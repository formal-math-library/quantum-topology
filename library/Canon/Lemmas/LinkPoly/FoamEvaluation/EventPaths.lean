/-
Lists of events in a plane and their references.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.EventGauge
import Canon.Lemmas.LinkPoly.FoamEvaluation.OpenPaths

/-!
# Lists of events in a plane

The events of a level are points of the plane marked as ups or downs, with the `n`th up joined to
the `n`th down by a reference.

* `GlFoam.eventPoints_map`, `GlFoam.eventGauge_map`: renamed events.
* `GlFoam.eventRefs`, `GlFoam.IsEventLevel`: references of a list of events.
-/

namespace GlFoam

variable {α β : Type*}

/-- Renaming commutes with taking the points of one kind from a list of events. -/
theorem eventPoints_map (f : α → β) (up : Bool) : ∀ l : List (Bool × α),
    eventPoints up (l.map fun x => (x.1, f x.2)) = (eventPoints up l).map f
  | [] => rfl
  | x :: l => by
    simp only [List.map_cons, eventPoints, eventPoints_map f up l]
    split_ifs <;> rfl

/-- The gauge sees only which events go up. -/
theorem eventGauge_map (f : α → β) : ∀ (e : ℤ) (l : List (Bool × α)),
    eventGauge e (l.map fun x => (x.1, f x.2)) = eventGauge e l
  | _, [] => rfl
  | e, x :: l => by simp only [List.map_cons, eventGauge, eventGauge_map]

/-- The references of a list of events: the `n`th up with the `n`th down. -/
def eventRefs [DecidableEq α] (L : List (Bool × α)) : Finset (α × α) :=
  ((eventPoints true L).zip (eventPoints false L)).toFinset

/-- A balanced list of different events whose ups and downs are the given points. -/
structure IsEventLevel (L : List (Bool × (ℝ × ℝ))) (up down : Set (ℝ × ℝ)) : Prop where
  balanced : (eventPoints true L).length = (eventPoints false L).length
  nodup : ∀ b, (eventPoints b L).Nodup
  refs : IsLevelReference (eventRefs L) up down

namespace IsEventLevel

variable {L : List (Bool × (ℝ × ℝ))} {U D : Set (ℝ × ℝ)}

end IsEventLevel

end GlFoam
