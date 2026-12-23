/-
The plumbing model in space and in the ball.
-/
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.Surgeries

/-!
# The place of the plumbing model

The knot of the plumbing model is put into space so that the square over which the top of the first
band crosses the top of the second one is the square face of the picture of `J`: the edges of the
first band are the upright sides, at height one, and the edges of the second band the level sides,
at height zero.  The time of the model is the depth in the ball.

## Main definitions

* `place`: the point of the model at a point of space.
* `ballPoint`: the point of the ball at a point of the model and a time.
* `firstShort`, `secondShort`: the parts of the tops of the bands in the square face.
-/

open Set

noncomputable section

namespace FurtherProofs.HaydenSundberg.Plumbing

/-- The point of the model at a point of space: the picture is turned by a right angle, `12` is the
width of a band, and the height zero of the picture is the top of the second band. -/
def place : EuclideanSpace ℝ (Fin 3) ≃ₜ ℂ × ℝ where
  toFun x := (⟨(22 - x 1) / 6, (x 0 - 18) / 6⟩, x 2 + 2)
  invFun p := !₂[18 + 6 * p.1.im, 22 - 6 * p.1.re, p.2 - 2]
  left_inv x := by
    ext i
    fin_cases i <;> simp <;> ring
  right_inv p := by
    ext <;> simp
  continuous_toFun := by
    have h : Continuous fun x : EuclideanSpace ℝ (Fin 3) =>
        (⟨(22 - x 1) / 6, (x 0 - 18) / 6⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (f := fun x : EuclideanSpace ℝ (Fin 3) => ((22 - x 1) / 6, (x 0 - 18) / 6)) (by fun_prop)
    fun_prop
  continuous_invFun := by
    fun_prop

/-- The point of the ball at a point of the model and a time: at the time `0` it is on the sphere,
at the time `1` half way to the centre. -/
def ballPoint (p : ℂ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (1 + p.2.2)⁻¹ • (Knot.stereoInv (place.symm (p.1, p.2.1)) : EuclideanSpace ℝ (Fin 4))

/-- The middle of the top of the first band. -/
def firstShort : Set (ℂ × ℝ) := {p | p.2 = 3 ∧ |p.1.im| ≤ 1 ∧ |p.1.re| ≤ 1 / 2}

/-- The middle of the top of the second band. -/
def secondShort : Set (ℂ × ℝ) := {p | p.2 = 2 ∧ |p.1.re| ≤ 1 ∧ |p.1.im| ≤ 1 / 2}

end FurtherProofs.HaydenSundberg.Plumbing

end
