import Canon.BorderedKnot.KauffmanState

/-!
# Small marked knot diagrams

Knot diagrams cut into rows, with a marked edge through the last minimum, for use in examples: a
circle, the closure of three positive and of three negative crossings of two strands, and a circle
with one twist.
-/

namespace Published2.BorderedKnotExamples

open _root_.BorderedKnot Diagram

/-- The circle, a diagram without crossings. -/
def circle : MarkedSlicedDiagram :=
  ⟨[[.max], [.min]], [[], [true, false], []], by decide, by decide, by decide⟩

/-- The closure of `σ₁³`, both strands upwards: a diagram of the right-handed trefoil. -/
def trefoil : MarkedSlicedDiagram :=
  ⟨[[.max], [.id, .max, .id], [.crossPos, .id, .id], [.crossPos, .id, .id], [.crossPos, .id, .id],
      [.id, .min, .id], [.min]],
    [[], [true, false], [true, true, false, false], [true, true, false, false],
      [true, true, false, false], [true, true, false, false], [true, false], []],
    by decide, by decide, by decide⟩

/-- The mirror image of `trefoil`. -/
def trefoilNeg : MarkedSlicedDiagram :=
  ⟨[[.max], [.id, .max, .id], [.crossNeg, .id, .id], [.crossNeg, .id, .id], [.crossNeg, .id, .id],
      [.id, .min, .id], [.min]],
    [[], [true, false], [true, true, false, false], [true, true, false, false],
      [true, true, false, false], [true, true, false, false], [true, false], []],
    by decide, by decide, by decide⟩

/-- A diagram of the unknot with one positive crossing, whose two strands run in opposite
directions. -/
def twist : MarkedSlicedDiagram :=
  ⟨[[.max], [.id, .id, .max], [.crossPos, .id, .id], [.id, .min, .id], [.min]],
    [[], [true, false], [true, false, false, true], [false, true, false, true], [false, true], []],
    by decide, by decide, by decide⟩

end Published2.BorderedKnotExamples
