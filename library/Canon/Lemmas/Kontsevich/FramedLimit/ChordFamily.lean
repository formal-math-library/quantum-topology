/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Kontsevich.PreliminaryFramed
import Canon.Lemmas.Kontsevich.Invariance.EdgePoint

/-!
# Finite families of chords that move with the height

The integral `Z(K, K_ε)` of a framed Morse knot and its push-off is an iterated integral over the
heights.  The critical points of the height cut each of the two curves into edges, and at a
height the chords are the pairs of an edge of `K` and an edge of `K_ε` that have this height.
So there are finitely many chords, each with a form and two feet that are functions of the
height, and the integral is a sum over the words in these chords.

## Main definitions

* `Kontsevich.FramedLimit.ChordFamily`: finitely many chords of a circle that move with the height.
* `ChordFamily.value`: the iterated integral of degree `m` with the values of a function of chord
  diagrams.
* `ChordFamily.term`: the iterated integral of degree `m`, as a class of chord diagrams.
* `Kontsevich.FramedLimit.mixedChords`: the chords between the edges of two knots.
-/

open ChordDiagram MeasureTheory

noncomputable section

namespace Kontsevich.FramedLimit

open Invariance

/-- Chords of a circle that move with the height, numbered by `E`: every chord has a form, the
coefficient of `dt`, which is zero at the heights that the chord does not have, and two feet,
points of the circle given by a coordinate. -/
structure ChordFamily (E : Type*) where
  /-- The coefficient of `dt` in the form of a chord at a height. -/
  form : E → ℝ → ℂ
  /-- The coordinates on the circle of the two feet of a chord at a height. -/
  foot : E → Bool → ℝ → ℝ

namespace ChordFamily

variable {E : Type*} (F : ChordFamily E)

/-- The chord diagram of the word `w` of chords at the heights `τ`. -/
def diagram {m : ℕ} (w : Fin m → E) (τ : Fin m → ℝ) : OnCircles 1 :=
  ofEndpoints fun j b => ((0 : Fin 1), F.foot (w j) b (τ j))

variable [Fintype E]

/-- The iterated integral of degree `m` with the values of the function `g` of chord diagrams:
the sum over the words of `m` chords of the integral, over the decreasing sequences of heights,
of the product of the forms times the value of `g` at the chord diagram of the word. -/
def value (m : ℕ) (g : OnCircles 1 → ℂ) : ℂ :=
  ∑ w : Fin m → E, ∫ τ in {τ : Fin m → ℝ | StrictAnti τ},
    (∏ j, F.form (w j) (τ j)) * g (F.diagram w τ)

/-- The iterated integral of degree `m` as a class of chord diagrams modulo the four-term
relations: every chord diagram with `m` chords times the integral of the words with this
diagram. -/
def term (m : ℕ) : Space ℂ 1 :=
  ∑ᶠ (D : OnCircles 1) (_ : D.order = m),
    F.value m (Set.indicator {D} fun _ => 1) • Space.of ℂ D

end ChordFamily

open Classical in
/-- The chords between the edges of the knot `K` and the edges of the knot `K'`, where the
pictures `M` and `M'` present the two knots with the critical parameters `s` and `s'`.  At a height
of both edges the form of a chord is `(4πi)⁻¹` times the signs of the two edges times the
coefficient of `dt` in `(dz - dz') / (z - z')`, and its feet are the parameters in `[0, 2π)` of the
two points. -/
def mixedChords (K K' : Knot3) (M M' : Picture) (s : Fin (M.c + 1) → ℝ)
    (s' : Fin (M'.c + 1) → ℝ) : ChordFamily (Fin M.c × Fin M'.c) where
  form q t :=
    if M.Alive q.1 t ∧ M'.Alive q.2 t then
      (4 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((bif M.up q.1 then 1 else -1) * (bif M'.up q.2 then 1 else -1)) *
          ((deriv (M.pos q.1) t - deriv (M'.pos q.2) t) / (M.pos q.1 t - M'.pos q.2 t))
    else 0
  foot q b t := bif b then (edgePoint K' s' q.2 t).2 else (edgePoint K s q.1 t).2

end Kontsevich.FramedLimit

end
