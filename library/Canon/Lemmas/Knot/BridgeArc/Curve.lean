/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The canonical bridge between two clocked curves

The single arc lemma (`Knot.BridgeArc.exists_isotopic_bridge`) replaces an arc of a knot of `ℝ³`
by a *bridge*: the arc keeps its two end pieces, lifted in the direction of the coordinate `1`,
and between them it runs up a collar, over a straight segment and down a collar.  For the new
arc to depend on the two end pieces only, and not on the way the knot runs through them, the end
pieces are given as clocked curves `γ₁`, `γ₂ : ℝ → ℝ³` and the bridge is one explicit curve over
the parameter interval `[0, 5]`, built from `Real.smoothTransition`.

## Main definitions

* `Knot.BridgeArc.bridgeLift`: the lift of the bridge, a function of the parameter.
* `Knot.BridgeArc.bridgeCurve`: the bridge.
-/

namespace Knot

namespace BridgeArc

/-- The lift of the canonical bridge over the parameter interval `[0, 5]`: it vanishes up to
`1 / 2` and from `9 / 2` on, increases up to its maximum `2 + L` at `5 / 2` and decreases after
it, and it is at least `1 + L` on `[2, 3]`. -/
noncomputable def bridgeLift (L v : ℝ) : ℝ :=
  (Real.smoothTransition (v - 1 / 2) - Real.smoothTransition (v - 7 / 2)) +
    L * (Real.smoothTransition (2 * v - 5 / 2) - Real.smoothTransition (2 * v - 13 / 2)) +
    (Real.smoothTransition (v - 3 / 2) - Real.smoothTransition (v - 5 / 2))

/-- The canonical bridge between two clocked curves `γ₁`, `γ₂` of `ℝ³`, over the parameter
interval `[0, 5]`: along `γ₁` from the clock value `ω₁` to `κ₁` on `[0, 1]`, a collar in the
direction of the coordinate `1` over `γ₁ κ₁` on `[1, 2]`, over the straight segment from
`γ₁ κ₁` to `γ₂ κ₂` on `[2, 3]`, a collar over `γ₂ κ₂` on `[3, 4]`, and along `γ₂` from `κ₂` to
`ω₂` on `[4, 5]`; everything is lifted by `bridgeLift L`. -/
noncomputable def bridgeCurve (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (ω₁ κ₁ κ₂ ω₂ L v : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  γ₁ (ω₁ + (κ₁ - ω₁) * Real.smoothTransition v) +
    Real.smoothTransition (v - 2) • (γ₂ κ₂ - γ₁ κ₁) +
    (γ₂ (κ₂ + (ω₂ - κ₂) * Real.smoothTransition (v - 4)) - γ₂ κ₂) +
    bridgeLift L v • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)

end BridgeArc

end Knot
