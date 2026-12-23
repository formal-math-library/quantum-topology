/-
The Kontsevich integral of a Morse knot depends only on its isotopy class and on its number of
critical points; in particular every Morse unknot with four critical points has the integral of
the hump.
-/
import Canon.Lemmas.Kontsevich.Invariance.Final

/-!
# The Kontsevich integral among Morse knots with the same number of critical points

The final Kontsevich integral `Z(K) / Z(H) ^ (c / 2)` is an isotopy invariant of Morse knots
(`Kontsevich.Invariance.finalIntegral_eq_of_isotopic`), and `Z(H)` is invertible.  Hence the
Kontsevich integral itself takes the same value on two isotopic Morse knots with the same number
of critical points (`Kontsevich.integral_eq_of_isotopic_of_numCritical_eq`).  Applied to the hump:
the series `Z(H)` does not depend on the curve chosen to draw the unknot with two maxima and two
minima (`Kontsevich.integral_eq_integral_hump`).
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram Invariance

/-- The inverse of the integral of the hump, multiplied by that integral, is one. -/
theorem inverse_integral_hump_mul : Ring.inverse (integral hump) * integral hump = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_integral hump)

/-- Two isotopic Morse knots with the same number of critical points of the height have the same
Kontsevich integral. -/
theorem integral_eq_of_isotopic_of_numCritical_eq {K K' : Knot3} (hK : K.IsMorse)
    (hK' : K'.IsMorse) (h : K.IsotopicB K') (hc : numCritical K 0 = numCritical K' 0) :
    integral K = integral K' := by
  have hI := finalIntegral_eq_of_isotopic hK hK' h
  rw [finalIntegral_knot hK, finalIntegral_knot hK', hc] at hI
  have hcancel : ∀ x : Completed ℂ 1, ∀ m : ℕ,
      x * Ring.inverse (integral hump) ^ m * integral hump ^ m = x := by
    intro x m
    rw [mul_assoc, ← mul_pow, inverse_integral_hump_mul, one_pow, mul_one]
  rw [← hcancel (integral K) (numCritical K' 0 / 2), hI, hcancel]

/-- A Morse knot isotopic to the hump with four critical points of the height has the same
Kontsevich integral as the hump: the series `Z(H)` does not depend on the curve that draws the
unknot with two maxima and two minima. -/
theorem integral_eq_integral_hump {U : Knot3} (hU : U.IsMorse) (h : U.IsotopicB hump)
    (hc : numCritical U 0 = 4) : integral U = integral hump :=
  integral_eq_of_isotopic_of_numCritical_eq hU isMorse_hump h (hc.trans numCritical_hump.symm)

end Kontsevich

end
