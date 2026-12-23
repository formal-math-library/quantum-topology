/-
The passages of the code of the double of the trefoil in cyclic order.
-/
import Canon.Lemmas.Knot.TrefoilDouble.Code

/-!
# The passages of the code of the double

The code has thirty-two passages.  Numbered along the double, they are the eight passages of the
twist and the clasp, `0`, `1`, `14`, `15`, `16`, `17`, `30`, `31`, and the twenty-four passages
`Knot.TrefoilDouble.passageIndex j a b` in which the strand `a` at the passage `j` of the trefoil
meets the strand `b` at the passage `j + 3`.

* `Knot.TrefoilDouble.dartIndex`: the passage of a dart.
* `Knot.TrefoilDouble.partner`, `Knot.TrefoilDouble.isUpper`, `Knot.TrefoilDouble.isPositive`: the
  passage that meets a given one, whether it is the upper one, and the sign of the crossing.
-/

namespace Knot.TrefoilDouble

open Diagram

/-- The passage that meets a given one. -/
def partner : Fin 32 → Fin 32 :=
  ![15, 30, 9, 22, 21, 10, 13, 18, 29, 2, 5, 26, 25, 6, 17, 0, 31, 14, 7, 24, 27, 4, 3, 28, 19, 12,
    11, 20, 23, 8, 1, 16]

/-- Whether a passage is the upper one. -/
def isUpper (k : Fin 32) : Bool := (0x33330ccf : ℕ).testBit k.val

/-- Whether the crossing of a passage is positive. -/
def isPositive (k : Fin 32) : Bool := (0xd99be667 : ℕ).testBit k.val

/-- The passage in which the strand `a` at the passage `j` of the trefoil meets the strand `b`. -/
def passageIndex (j : Fin 6) (a b : Fin 2) : Fin 32 :=
  if a = 0 then ⟨2 + 2 * j.val + (b.val + j.val) % 2, by omega⟩
  else ⟨18 + 2 * (5 - j.val) + (b.val + j.val + 1) % 2, by omega⟩

/-- The passage of a dart. -/
def dartIndex (d : code.Dart) : Fin 32 :=
  if d.2 = 0 ∨ d.2 = 2 then
    (![13, 12, 18, 19, 9, 8, 22, 23, 5, 4, 26, 27, 1, 17, 0, 16] : Fin 16 → Fin 32) d.1
  else (![6, 25, 7, 24, 2, 29, 3, 28, 10, 21, 11, 20, 30, 14, 15, 31] : Fin 16 → Fin 32) d.1

/-- Meeting passages agree, and one of them is the upper one. -/
theorem partner_spec : ∀ k, partner (partner k) = k ∧ isUpper (partner k) = (!isUpper k) ∧
    isPositive (partner k) = isPositive k := by
  decide +kernel

/-- The passages over the trefoil meet as its branches do. -/
theorem passageIndex_spec : ∀ j a b, partner (passageIndex j a b) = passageIndex (j + 3) b a ∧
    isUpper (passageIndex j a b) = decide (j.val % 2 = 0) ∧
      isPositive (passageIndex j a b) = decide (a = b) := by
  decide +kernel

/-- The four crossings away from the trefoil. -/
theorem extra_spec : ∀ k ∈ ([1, 17, 0, 16] : List (Fin 32)),
    isUpper k = true ∧ isPositive k = true := by
  decide +kernel

/-- An upper passage is one of these four, or lies over the trefoil at an even passage. -/
theorem exists_of_isUpper : ∀ k, isUpper k = true → k ∈ ([1, 17, 0, 16] : List (Fin 32)) ∨
    ∃ j a b, j.val % 2 = 0 ∧ k = passageIndex j a b := by
  decide +kernel

/-- The two darts of a strand have one passage, and meeting strands meeting passages. -/
theorem dartIndex_spec : (∀ d, dartIndex (code.opp d) = dartIndex d) ∧
    ∀ c, dartIndex (c, 1) = partner (dartIndex (c, 0)) ∧
      code.oddOver c = isUpper (dartIndex (c, 1)) ∧
      (direction.out (c, 0) == direction.out (c, 1)) =
        (isUpper (dartIndex (c, 0)) == isPositive (dartIndex (c, 0))) := by
  decide +kernel

/-- Different crossings have different passages. -/
theorem eq_of_dartIndex_eq : ∀ c c' : code.Crossing,
    dartIndex (c, 0) = dartIndex (c', 0) ∨ dartIndex (c, 0) = dartIndex (c', 1) → c = c' := by
  decide +kernel

/-- Every passage belongs to a crossing. -/
theorem exists_dartIndex_eq : ∀ k, ∃ c : code.Crossing,
    dartIndex (c, 0) = k ∨ dartIndex (c, 1) = k := by
  decide +kernel

/-- The arcs lead from each passage to the next. -/
theorem dartIndex_edge : ∀ d, direction.out d = true →
    (dartIndex (code.edge d)).val = (dartIndex d).val + 1 ∨
      ((dartIndex d).val + 1 = 32 ∧ (dartIndex (code.edge d)).val = 0) := by
  decide +kernel

end Knot.TrefoilDouble
