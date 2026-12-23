/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.FrameSimplices

/-!
# Atlases of a bundle of frames

On a fine enough cover of its base a bundle of frames has sections that differ by unitary operators,
and the products of these differ by scalars with real phases.  The alternating sums of the phases
are integers.

## Main definitions

* `Supplements.FrameAtlas`: local frames, the unitary operators between them, and the phases.
* `Supplements.FrameAtlas.number`: the integers.

## Main results

* `Supplements.FrameAtlas.coe_number`: the integers are the alternating sums of the phases.
-/

noncomputable section

namespace Supplements

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Q Y I : Type}
  [TopologicalSpace Q] [TopologicalSpace Y]

/-- An **atlas** of a bundle of frames on the members `U i` of a cover of its base: local frames,
the unitary operators between them, and the real phases of the scalars by which the products of
these operators differ. -/
structure FrameAtlas (q : C(Q, Y)) (a : C(Q × StrongUnitary H, Q)) (U : I → Set Y) where
  /-- The local frames. -/
  frame : I → Y → Q
  /-- The unitary operators between them. -/
  transition : I → I → Y → StrongUnitary H
  /-- The phases of the scalars by which the products of the operators differ. -/
  phase : I → I → I → Y → ℝ
  /-- The frames are continuous. -/
  continuousOn_frame : ∀ i, ContinuousOn (frame i) (U i)
  /-- They lie over their points. -/
  proj_frame : ∀ {i y}, y ∈ U i → q (frame i y) = y
  /-- The operators are continuous. -/
  continuousOn_transition : ∀ i j, ContinuousOn (transition i j) (U i ∩ U j)
  /-- They take one frame to the other. -/
  act_transition : ∀ {i j y}, y ∈ U i → y ∈ U j → a (frame i y, transition i j y) = frame j y
  /-- The phases are continuous. -/
  continuousOn_phase : ∀ i j k, ContinuousOn (phase i j k) (U i ∩ U j ∩ U k)
  /-- The products of the operators differ by the scalars with these phases. -/
  transition_mul : ∀ {i j k y}, y ∈ U i → y ∈ U j → y ∈ U k →
    transition i j y * transition j k y = scalar H (phase i j k y) * transition i k y

namespace FrameAtlas

variable {q : C(Q, Y)} {a : C(Q × StrongUnitary H, Q)} {U : I → Set Y} (F : FrameAtlas q a U)

/-- The integers that are the alternating sums of the phases. -/
def number (i j k l : I) (y : Y) : ℤ :=
  ⌊F.phase j k l y - F.phase i k l y + F.phase i j l y - F.phase i j k y⌋

/-- **The alternating sums of the phases are integers**, as the product of operators is
associative. -/
theorem coe_number [Nontrivial H] {i j k l : I} {y : Y} (hi : y ∈ U i) (hj : y ∈ U j) (hk : y ∈ U k)
    (hl : y ∈ U l) : (F.number i j k l y : ℝ) =
      F.phase j k l y - F.phase i k l y + F.phase i j l y - F.phase i j k y := by
  have e₁ : scalar H (F.phase j k l y + F.phase i j l y) * F.transition i l y =
      scalar H (F.phase i j k y + F.phase i k l y) * F.transition i l y := by
    rw [scalar_add, scalar_add, mul_assoc, mul_assoc, ← F.transition_mul hi hj hl,
      ← F.transition_mul hi hk hl, ← mul_assoc, ← mul_assoc, ← F.transition_mul hi hj hk,
      ← mul_scalar, mul_assoc, ← F.transition_mul hj hk hl, mul_assoc]
  obtain ⟨N, hN⟩ := exists_int_of_scalar_mul_eq e₁
  have e₂ : F.phase j k l y - F.phase i k l y + F.phase i j l y - F.phase i j k y = N := by
    rw [hN]
    ring
  rw [number, e₂, Int.floor_intCast]

end FrameAtlas

end Supplements
