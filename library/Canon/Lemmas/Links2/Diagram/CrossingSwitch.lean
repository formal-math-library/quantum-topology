/-
Walks along a sliced diagram do not see which strand of a crossing is in front.
-/
import Canon.Diagram.Sliced

/-!
# Exchanging over and under in a sliced diagram

The ends of the elementary pieces, the way a strand passes through a piece and the directions that
fit a piece are the same for the two kinds of crossings.

## Main results

* `Diagram.Elementary.switch`: the elementary piece with over and under exchanged.
* `Diagram.Sliced.orbit_congr`: the walks along two words agree when their rows are equal or differ
  by exchanging over and under.
-/

namespace Diagram

namespace Elementary

/-- The elementary piece with over and under exchanged. -/
def switch : Elementary → Elementary
  | .crossPos => .crossNeg
  | .crossNeg => .crossPos
  | e => e

theorem switch_switch (e : Elementary) : e.switch.switch = e := by
  cases e <;> rfl

theorem ends_switch (e : Elementary) (b : Bool) : e.switch.ends b = e.ends b := by
  cases e <;> rfl

theorem through_switch (e : Elementary) (x : Bool × ℕ) : e.switch.through x = e.through x := by
  cases e <;> rfl

end Elementary

theorem simpleEnds_map_switch (s : List Elementary) (b : Bool) :
    simpleEnds (s.map Elementary.switch) b = simpleEnds s b := by
  simp [simpleEnds, Function.comp_def, Elementary.ends_switch]

theorem simpleThrough_map_switch (s : List Elementary) (x : Bool × ℕ) :
    simpleThrough (s.map Elementary.switch) x = simpleThrough s x := by
  induction s generalizing x with
  | nil => rfl
  | cons e s ih =>
    simp only [List.map_cons, simpleThrough, Elementary.ends_switch, Elementary.through_switch, ih]

namespace Sliced

theorem orientedRow_map_switch (s : List Elementary) (t b : List Bool) :
    orientedRow (s.map Elementary.switch) t b = orientedRow s t b := by
  induction s generalizing t b with
  | nil => rfl
  | cons e s ih =>
    cases e <;> rcases t with _ | ⟨x₀, _ | ⟨x₁, t⟩⟩ <;> rcases b with _ | ⟨y₀, _ | ⟨y₁, b⟩⟩ <;>
      simp [orientedRow, Elementary.switch, ih]

/-- The walks along two words agree when their rows are equal or differ by exchanging over and
under. -/
theorem orbit_congr {v w : List (List Elementary)} (hl : v.length = w.length)
    (h : ∀ j, layer v j = layer w j ∨ layer v j = (layer w j).map Elementary.switch)
    (g : ℕ × Bool × ℕ) : orbit v g = orbit w g := by
  have hexit : ∀ x, exit v x = exit w x := fun x => by
    rcases h x.1 with h | h <;> simp only [exit, h, simpleThrough_map_switch]
  have hnum : numEnds v = numEnds w := by
    unfold numEnds
    congr 1
    refine List.ext_getElem (by simpa using hl) fun j h₁ h₂ => ?_
    have hv : j < v.length := by simpa using h₁
    have hw : j < w.length := by simpa using h₂
    have h := h j
    simp only [layer, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv,
      List.getElem?_eq_getElem hw, Option.getD_some] at h
    rcases h with h | h <;> simp only [List.getElem_map, h, simpleEnds_map_switch]
  have haux : ∀ n x, orbitAux v g n x = orbitAux w g n x := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro x
      simp only [orbitAux, next, hexit, isOuter, hl, ih]
      rfl
  rw [orbit, hnum, haux, orbit]

end Sliced

end Diagram
