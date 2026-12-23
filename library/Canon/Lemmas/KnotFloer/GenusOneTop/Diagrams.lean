/-
Grid diagrams of the trefoils and of the figure-eight knot with one state in the top grading.
-/
import Canon.Grid.Grading
import Canon.Lemmas.Grid.BraidWord
import Canon.Lemmas.Grid.HomologyCertificate

/-!
# Genus one fibred knots as grid diagrams with one top state

Three grid diagrams whose braid words are the standard words of the trefoils, on two strands, and
of the figure-eight knot, on three strands.  In each of them exactly one grid state has Alexander
grading one, no state has a greater one, and no rectangle counted by the hat differential of the
column `0` leaves that state.

## Main results

* `Grid.Diagram.rightTrefoilBraided`, `Grid.Diagram.leftTrefoilBraided`,
  `Grid.Diagram.figureEightBraided`: the diagrams;
* `Grid.Diagram.rightTrefoilBraided_top`, `Grid.Diagram.leftTrefoilBraided_top`,
  `Grid.Diagram.figureEightBraided_top`: the top states.
-/

namespace Grid.Diagram

/-- A grid diagram of grid number five whose braid word is `σ₀ ^ 3`. -/
def rightTrefoilBraided : Diagram 5 :=
  ⟨⟨![0, 4, 3, 2, 1], ![0, 4, 3, 2, 1], by decide, by decide⟩,
    ⟨![2, 1, 0, 4, 3], ![2, 1, 0, 4, 3], by decide, by decide⟩, by decide⟩

/-- A grid diagram of grid number five whose braid word is `σ₀⁻¹ ^ 3`. -/
def leftTrefoilBraided : Diagram 5 :=
  ⟨1, ⟨![3, 4, 0, 1, 2], ![2, 3, 4, 0, 1], by decide, by decide⟩, by decide⟩

/-- A grid diagram of grid number six whose braid word is `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`. -/
def figureEightBraided : Diagram 6 :=
  ⟨⟨![0, 3, 4, 2, 1, 5], ![0, 4, 3, 1, 2, 5], by decide, by decide⟩,
    ⟨![4, 5, 1, 0, 3, 2], ![3, 2, 5, 4, 0, 1], by decide, by decide⟩, by decide⟩

set_option maxRecDepth 100000 in
/-- The braid word of `Grid.Diagram.rightTrefoilBraided`. -/
theorem rightTrefoilBraided_braidLetters :
    rightTrefoilBraided.braidStrands = 2 ∧
      rightTrefoilBraided.braidLetters = [(0, true), (0, true), (0, true)] := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The braid word of `Grid.Diagram.leftTrefoilBraided`. -/
theorem leftTrefoilBraided_braidLetters :
    leftTrefoilBraided.braidStrands = 2 ∧
      leftTrefoilBraided.braidLetters = [(0, false), (0, false), (0, false)] := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The braid word of `Grid.Diagram.figureEightBraided`. -/
theorem figureEightBraided_braidLetters :
    figureEightBraided.braidStrands = 3 ∧
      figureEightBraided.braidLetters = [(0, true), (1, false), (0, true), (1, false)] := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The link of `Grid.Diagram.rightTrefoilBraided` is a knot. -/
theorem rightTrefoilBraided_comp (i j : Fin 5) :
    rightTrefoilBraided.comp i = rightTrefoilBraided.comp j := by
  revert i j
  decide +kernel

set_option maxRecDepth 100000 in
/-- The link of `Grid.Diagram.leftTrefoilBraided` is a knot. -/
theorem leftTrefoilBraided_comp (i j : Fin 5) :
    leftTrefoilBraided.comp i = leftTrefoilBraided.comp j := by
  revert i j
  decide +kernel

set_option maxRecDepth 100000 in
/-- The link of `Grid.Diagram.figureEightBraided` is a knot. -/
theorem figureEightBraided_comp (i j : Fin 6) :
    figureEightBraided.comp i = figureEightBraided.comp j := by
  revert i j
  decide +kernel

set_option maxRecDepth 100000 in
/-- Exactly one state of `Grid.Diagram.rightTrefoilBraided` has Alexander grading at least one:
it has Alexander grading one and Maslov grading zero, and no counted rectangle leaves it. -/
theorem rightTrefoilBraided_top :
    ∃ x₀ : Equiv.Perm (Fin 5), rightTrefoilBraided.maslov x₀ = 0 ∧
      (∀ c, rightTrefoilBraided.alexander x₀ c = 1) ∧
      (∀ x c, x ≠ x₀ → rightTrefoilBraided.alexander x c < 1) ∧
      ∀ a c, ¬ rightTrefoilBraided.RectAllowed {0} x₀ a c :=
  ⟨⟨![1, 0, 4, 3, 2], ![1, 0, 4, 3, 2], by decide, by decide⟩, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
/-- Exactly one state of `Grid.Diagram.leftTrefoilBraided` has Alexander grading at least one:
it has Alexander grading one and Maslov grading two, and no counted rectangle leaves it. -/
theorem leftTrefoilBraided_top :
    ∃ x₀ : Equiv.Perm (Fin 5), leftTrefoilBraided.maslov x₀ = 2 ∧
      (∀ c, leftTrefoilBraided.alexander x₀ c = 1) ∧
      (∀ x c, x ≠ x₀ → leftTrefoilBraided.alexander x c < 1) ∧
      ∀ a c, ¬ leftTrefoilBraided.RectAllowed {0} x₀ a c :=
  ⟨⟨![3, 4, 0, 1, 2], ![2, 3, 4, 0, 1], by decide, by decide⟩, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 100000 in
/-- Exactly one state of `Grid.Diagram.figureEightBraided` has Alexander grading at least one:
it has Alexander grading one and Maslov grading one, and no counted rectangle leaves it. -/
theorem figureEightBraided_top :
    ∃ x₀ : Equiv.Perm (Fin 6), figureEightBraided.maslov x₀ = 1 ∧
      (∀ c, figureEightBraided.alexander x₀ c = 1) ∧
      (∀ x c, x ≠ x₀ → figureEightBraided.alexander x c < 1) ∧
      ∀ a c, ¬ figureEightBraided.RectAllowed {0} x₀ a c :=
  ⟨⟨![4, 5, 0, 3, 2, 1], ![2, 5, 4, 3, 0, 1], by decide, by decide⟩, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end Grid.Diagram
