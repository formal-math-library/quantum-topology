/-
An open collar around the hole of the one-holed torus.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.SquareCollar

/-!
# The rim of the one-holed torus

The collar of the boundary of the one-holed torus contains an open annulus around the hole.

## Main results

* `FurtherTheory.exists_rim_collar`.
-/

open Set Metric Topology Manifold3

namespace FurtherTheory

/-- **An open annulus around the hole.** -/
theorem exists_rim_collar : ∃ κ : Circle × ℝ → HoledTorus.Surface, Continuous κ ∧
    Function.Injective κ ∧
    (∀ p, ((κ p).1.1 : ℂ).re < 1 / 2 ∧ ((κ p).1.2 : ℂ).re < 1 / 2) ∧
    ∀ (d : closedBall (0 : ℂ) 1 → HoledTorus.Surface) (ζ : Circle → Circle), Continuous d →
      Continuous ζ → (∀ z, d (Circle.toClosedBall z) = κ (ζ z, 0)) →
      ∃ Z : closedBall (0 : ℂ) 1 → Circle, Continuous Z ∧ ∀ z, Z (Circle.toClosedBall z) = ζ z := by
  obtain ⟨κ, hκ, hinj, hsin, -, hdisc⟩ := exists_square_collar
  have hmem : ∀ r : ℝ, 1 / 4 + Real.arctan r / 8 ∈ Ioo (0 : ℝ) (1 / 2) := fun r => by
    have h1 := Real.neg_pi_div_two_lt_arctan r
    have h2 := Real.arctan_lt_pi_div_two r
    have h3 := Real.pi_le_four
    constructor <;> linarith
  let φ : ℝ → unitInterval := fun r => ⟨_, (hmem r).1.le, (hmem r).2.le.trans (by norm_num)⟩
  have hφ : Continuous φ := by fun_prop
  refine ⟨fun p => κ (p.1, φ p.2), by fun_prop, fun p q h => ?_, fun p => max_lt_iff.1 ?_,
    hdisc (φ 0)⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (hinj h)
    have h3 : 1 / 4 + Real.arctan p.2 / 8 = 1 / 4 + Real.arctan q.2 / 8 := congrArg Subtype.val h2
    exact Prod.ext h1 (Real.arctan_injective (by linarith))
  · rw [hsin, ← sin_third_half, sin_third_lt_iff]
    exact (hmem p.2).2

end FurtherTheory
