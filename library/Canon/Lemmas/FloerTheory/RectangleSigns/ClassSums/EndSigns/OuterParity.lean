/-
The parities of the ends of isolated rectangles and of the discs at their outer vertices.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Degree

/-!
# The parities at the outer vertices

The levels of the ends of an isolated rectangle give the index minus one, so the ends have odd
parity in all, whatever the whole turns of the shift; so have the two ends of a disc of odd index.
These decide the signs of gluing at the first and last vertices (Ozsváth and Szabó, proof of
Theorem 8.16, with signs).

## Main results

* `FloerTheory.RectangleSigns.sum_endParity_of_index`: the parity of an isolated rectangle.
* `FloerTheory.RectangleSigns.endParity_add_of_disc`: the parity of a disc.
-/

open Set HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation
open FarFloer.Signs (endParity)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.RectangleSigns

/-- **Whole turns keep the parity of an end.** -/
theorem endParity_shiftEnd {d : ℕ} [NeZero d] (k : ℤ) (a : Fin d → ℝ) :
    endParity (shiftEnd k a) = endParity a := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  simp only [endParity, sum_floor_shiftEnd]
  push_cast
  rw [h2, zero_mul, add_zero]

/-- **Levels with an odd index have odd parity**: the index formula of an isolated rectangle
modulo two. -/
theorem sum_endParity_of_index {d : ℕ} {a b c e : Fin d → ℝ} {k : ℤ}
    (h : -1 = ∑ r, ⌊e r / π⌋ - ∑ r, ⌊a r / π⌋ - ∑ r, ⌊b r / π⌋ - ∑ r, ⌊c r / π⌋ + 2 * k -
      2 * d) :
    endParity a + endParity b + endParity c + endParity e = 1 := by
  have e' := congrArg (fun n : ℤ => (n : ZMod 2)) h
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h1 : (-1 : ZMod 2) = 1 := rfl
  push_cast at e'
  rw [h2, h1, zero_mul, zero_mul, add_zero, sub_zero] at e'
  simp only [endParity]
  push_cast
  simp only [CharTwo.sub_eq_add] at e'
  linear_combination e'.symm

/-- **A disc of odd index has ends of odd parity.** -/
theorem endParity_add_of_disc {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
    {F : FramedTori (d := d) Tα Tβ} {r : StripRep d X}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {b : StripBorder d}
    (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally) (hr : r.IsOver φ)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hodd : ((b.m + b.n : ℕ) : ZMod 2) = 1) :
    endParity (F.angle x) + endParity (F.angle y) = 1 := by
  rw [FarFloer.Signs.endParity_eq_add hJ hF hr hb, hodd]
  generalize endParity (F.angle y) = p
  revert p
  decide


end FloerTheory.RectangleSigns

end
