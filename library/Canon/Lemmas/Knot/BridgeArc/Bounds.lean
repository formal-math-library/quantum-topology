import Canon.Lemmas.Knot.BridgeArc.Curve

/-!
# Where the canonical bridge lies

The canonical bridge `Knot.BridgeArc.bridgeCurve` between two clocked curves consists of three
parts: up to the parameter `2` it lies over the first curve, from the parameter `3` on over the
second, and between the parameters `1` and `4` over the segment that joins the two collar
points. Its lift stays between `0` and `2 + L`.

## Main statements

* `Knot.BridgeArc.bridgeLift_nonneg`, `Knot.BridgeArc.bridgeLift_le`: bounds for the lift.
* `Knot.BridgeArc.bridgeCurve_of_le`, `Knot.BridgeArc.bridgeCurve_of_mem`,
  `Knot.BridgeArc.bridgeCurve_of_ge`: the three parts of the bridge.
-/

namespace Knot

namespace BridgeArc

/-- The lift of the canonical bridge is nowhere negative. -/
theorem bridgeLift_nonneg {L : ℝ} (hL : 0 ≤ L) (v : ℝ) : 0 ≤ bridgeLift L v := by
  have h1 := Real.smoothTransition.monotone (show v - 7 / 2 ≤ v - 1 / 2 by linarith)
  have h2 := Real.smoothTransition.monotone (show 2 * v - 13 / 2 ≤ 2 * v - 5 / 2 by linarith)
  have h3 := Real.smoothTransition.monotone (show v - 5 / 2 ≤ v - 3 / 2 by linarith)
  have h4 := mul_nonneg hL (sub_nonneg.2 h2)
  unfold bridgeLift
  linarith

/-- The lift of the canonical bridge is at most `2 + L`. -/
theorem bridgeLift_le {L : ℝ} (hL : 0 ≤ L) (v : ℝ) : bridgeLift L v ≤ 2 + L := by
  have a1 := Real.smoothTransition.le_one (v - 1 / 2)
  have a2 := Real.smoothTransition.nonneg (v - 7 / 2)
  have b1 := Real.smoothTransition.le_one (2 * v - 5 / 2)
  have b2 := Real.smoothTransition.nonneg (2 * v - 13 / 2)
  have c1 := Real.smoothTransition.le_one (v - 3 / 2)
  have c2 := Real.smoothTransition.nonneg (v - 5 / 2)
  have h4 := mul_le_mul_of_nonneg_left (show Real.smoothTransition (2 * v - 5 / 2) -
    Real.smoothTransition (2 * v - 13 / 2) ≤ 1 by linarith) hL
  unfold bridgeLift
  linarith

variable (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (ω₁ κ₁ κ₂ ω₂ L : ℝ)

/-- Up to the parameter `2` the canonical bridge lies over the first curve. -/
theorem bridgeCurve_of_le {v : ℝ} (hv : v ≤ 2) :
    bridgeCurve γ₁ γ₂ ω₁ κ₁ κ₂ ω₂ L v =
      γ₁ (ω₁ + (κ₁ - ω₁) * Real.smoothTransition v) +
        bridgeLift L v • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  unfold bridgeCurve
  rw [Real.smoothTransition.zero_of_nonpos (show v - 2 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show v - 4 ≤ 0 by linarith)]
  simp

/-- Between the parameters `1` and `4` the canonical bridge lies over the segment that joins the
two collar points. -/
theorem bridgeCurve_of_mem {v : ℝ} (h1 : 1 ≤ v) (h4 : v ≤ 4) :
    bridgeCurve γ₁ γ₂ ω₁ κ₁ κ₂ ω₂ L v =
      γ₁ κ₁ + Real.smoothTransition (v - 2) • (γ₂ κ₂ - γ₁ κ₁) +
        bridgeLift L v • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  unfold bridgeCurve
  rw [Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.zero_of_nonpos (show v - 4 ≤ 0 by linarith)]
  simp

/-- From the parameter `3` on the canonical bridge lies over the second curve. -/
theorem bridgeCurve_of_ge {v : ℝ} (hv : 3 ≤ v) :
    bridgeCurve γ₁ γ₂ ω₁ κ₁ κ₂ ω₂ L v =
      γ₂ (κ₂ + (ω₂ - κ₂) * Real.smoothTransition (v - 4)) +
        bridgeLift L v • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  unfold bridgeCurve
  rw [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ v by linarith),
    Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ v - 2 by linarith)]
  simp

end BridgeArc

end Knot
