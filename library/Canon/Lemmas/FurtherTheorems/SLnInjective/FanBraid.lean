/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BottomWord
import Canon.Lemmas.FurtherTheorems.SLnInjective.FanSlide

/-!
# Braids of vertices over a face

Some vertices over a face move, with their edges, to other places, in front of or beside each other,
while the strands through the ports and the other vertices rest.

## Main definitions

* `FurtherTheorems.SLnInjective.IsFanBraid`: the framed tangle that the edges of the vertices and the
  other strands trace out.
-/

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a c : ℕ} {ι : Type*}

/-- In the framed tangle `X` the edges of vertices with the signs `s i` move along the paths `g i`
between the bottom and the top.  The row of vertices is `P` at the bottom and `P'` at the top; those
in `R` and the strands through the ports with the directions `w` rest. -/
structure IsFanBraid (n : ℕ) (w : Fin 3 → List Bool) (R P P' : List (ℝ × Bool)) (s : ι → Bool)
    (g : ι → ℝ → Space) (X : FramedTangleB a c) : Prop where
  /-- The paths are smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (g i)
  /-- The paths keep the distance from the bottom. -/
  apply_zero : ∀ i t, g i t 0 = 0
  /-- The paths are bounded. -/
  bounded : ∃ M, ∀ i t, |g i t 1| ≤ M ∧ |g i t 2| ≤ M
  /-- The vertices do not meet each other. -/
  apart : ∀ i j, i ≠ j → ∀ t, 3 / 4 < |g i t 1 - g j t 1| ∨ 1 / 4 < |g i t 2 - g j t 2|
  /-- The vertices do not meet those that rest. -/
  rest : ∀ b ∈ R, ∀ i t, 5 / 8 < |b.1 - g i t 1| ∨ 1 / 8 < |g i t 2|
  /-- The vertices do not meet the strands through the ports. -/
  port : ∀ k i t, 5 / 8 < |portPlace k - g i t 1| ∨ 1 / 8 < |g i t 2|
  /-- The paths begin on the bottom line. -/
  left : ∀ i, g i 0 2 = 0
  /-- The paths end on the bottom line. -/
  right : ∀ i, g i 1 2 = 0
  /-- The vertices at the beginning. -/
  mem_left : ∀ p, p ∈ P ↔ p ∈ R ∨ ∃ i, p = (g i 0 1, s i)
  /-- The vertices at the end. -/
  mem_right : ∀ p, p ∈ P' ↔ p ∈ R ∨ ∃ i, p = (g i 1 1, s i)
  /-- The tangle has the height one. -/
  height : X.height = 1
  /-- The tangle has plain ends. -/
  plain : IsPlain X
  /-- The framed points of the tangle. -/
  picture : ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ z ≤ 1 / 4, u z = 0) ∧ (∀ z, 3 / 4 ≤ z → u z = 1) ∧
    tanglePicture X = vertPicture 1 (rowPlaces n w R) ∪
      ⋃ i, tangentPairMap (J' := 𝓡 3) (levelShift fun z => g i (u z) - !₂[0, 3, 0]) ''
        vertPicture 1 (fanLegs n (s i))

end FurtherTheorems.SLnInjective
