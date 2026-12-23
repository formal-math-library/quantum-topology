/-
The arcs of a standard tangle.
-/
import Canon.Lemmas.FloerLinks.MoveStep.MoveMaps

/-!
# The arcs of a standard tangle

A relation that holds of a segment and itself and is kept by steps along the diagram inside the
disc holds of any segment and those that it precedes.  So where a tangle enters the disc and
where it leaves it determine which points it joins, once each arc is followed.

* `FloerLinks.MovePlacement.of_precedes`: the induction along an arc.
* `FloerLinks.MovePlacement.joins_iff_of_arcs`: the joined points.
-/

open GlFoam FoamCat

namespace FloerLinks.MovePlacement

variable {D : DrawnDiagram} {U : Set (ℝ × ℝ)}

/-- What is kept by steps along the diagram inside the disc holds along each arc. -/
theorem of_precedes {P : Fin D.numEdges → Fin D.numEdges → Prop} (hrefl : ∀ x, P x x)
    (hstep : ∀ x y z, P x y → InDisc D U y → InDisc D U z → D.tail z = D.head y → P x z)
    {x y : Fin D.numEdges} (h : Precedes D U x y) : P x y := by
  induction h with
  | refl => exact hrefl x
  | @tail y z _ hyz ih => exact hstep x y z ih hyz.1 hyz.2.1 hyz.2.2

/-- A segment and one that it precedes lie on one arc. -/
theorem sameArc_of_precedes {x y : Fin D.numEdges} (h : Precedes D U x y) : SameArc D U x y := by
  induction h with
  | refl => exact .refl
  | tail _ hyz ih => exact ih.tail ⟨hyz.1, hyz.2.1, .inl hyz.2.2⟩

/-- **The points that are joined**, when the entries and exits and the number of the arc of each
segment are known. -/
theorem joins_iff_of_arcs {n : ℕ} (a b : Fin n → Fin D.numEdges) (κ : Fin D.numEdges → Fin n)
    (hentry : ∀ x, IsEntry D U x ↔ ∃ i, x = a i) (hexit : ∀ x, IsExit D U x ↔ ∃ i, x = b i)
    (hpath : ∀ i, Precedes D U (a i) (b i)) (hκ : ∀ i, κ (a i) = i ∧ κ (b i) = i)
    (hstep : ∀ x y, InDisc D U x → InDisc D U y → D.tail y = D.head x → κ x = κ y)
    (p q : ℝ × ℝ) : Joins D U p q ↔ ∃ i, D.tail (a i) = p ∧ D.head (b i) = q := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy, rfl, rfl⟩
    obtain ⟨i, rfl⟩ := (hentry x).1 hx
    obtain ⟨j, rfl⟩ := (hexit y).1 hy
    have := of_precedes (P := fun x y => κ x = κ y) (fun _ => rfl)
      (fun x y z h hy hz hyz => h.trans (hstep y z hy hz hyz)) hxy
    rw [(hκ i).1, (hκ j).2] at this
    exact ⟨i, rfl, by rw [this]⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨_, _, (hentry _).2 ⟨i, rfl⟩, (hexit _).2 ⟨i, rfl⟩, hpath i, rfl, rfl⟩

end FloerLinks.MovePlacement
