/-
The Kontsevich integral of a sum of two stacked Morse knots.
-/
import Canon.Lemmas.Kontsevich.Invariance.BridgeMorse
import Canon.Lemmas.Kontsevich.Invariance.PresentsMorseLike
import Canon.Lemmas.Kontsevich.Invariance.PresentsCount
import Canon.Lemmas.Kontsevich.Universal
import Canon.Lemmas.Kontsevich.Sum.Splice

/-!
# The Kontsevich integral of a stacked sum

Let the Morse knots `J`, `J_U` and `J_L` be presented by pictures `M`, `U` and `L` such that `M`
is the sum of `U` and `L` along a level (`Picture.IsSum`): the knot `J` follows `J_U` above the
level and `J_L` below it.  Then the Kontsevich integral of `J` is the product of the Kontsevich
integrals of `J_U` and `J_L`, the height has two critical points fewer on `J` than on `J_U` and
`J_L` together, and so the normalised integral of `J` is the product of the normalised integrals
of `J_U` and `J_L`.

* `Kontsevich.integral_eq_mul_of_isSum`: the Kontsevich integral.
* `Kontsevich.numCritical_add_two_of_isSum`: the critical points.
* `Kontsevich.finalIntegral_eq_of_isSum`, `Kontsevich.normalizedIntegral_eq_mul_of_isSum`: the
  final and the normalised integral.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram Invariance

variable {J JU JL : Knot3} {M U L : Picture} {p q : ℕ} {h : ℝ}

/-- The Kontsevich integral of a Morse knot that follows a Morse knot `J_U` above a level and a
Morse knot `J_L` below it is the product of the Kontsevich integrals of `J_U` and `J_L`. -/
theorem integral_eq_mul_of_isSum (hJ : J.IsMorse) (hJU : JU.IsMorse) (hJL : JL.IsMorse)
    (hM : M.Presents J) (hU : U.Presents JU) (hL : L.Presents JL) (hS : M.IsSum U L p q h) :
    integral J = integral JU * integral JL := by
  funext m
  apply Subtype.ext
  rw [Completed.mul_apply]
  show integral.term J m =
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, integral.term JU x.1 * integral.term JL x.2
  rw [integral_term_eq_of_presents hM (hM.isMorseLike hJ) m,
    hS.term_eq (hM.isMorseLike hJ) (hU.isMorseLike hJU) (hL.isMorseLike hJL) m]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_term_eq_of_presents hU (hU.isMorseLike hJU),
    integral_term_eq_of_presents hL (hL.isMorseLike hJL)]

/-- A knot that follows a knot `J_U` above a level and a knot `J_L` below it has two critical
points of the height fewer than `J_U` and `J_L` together: the minimum of the cup of `J_U` and the
maximum of the cap of `J_L` are lost. -/
theorem numCritical_add_two_of_isSum (hM : M.Presents J) (hU : U.Presents JU)
    (hL : L.Presents JL) (hS : M.IsSum U L p q h) :
    numCritical J 0 + 2 = numCritical JU 0 + numCritical JL 0 := by
  rw [hM.numCritical_eq, hU.numCritical_eq, hL.numCritical_eq, hS.c_sum, hS.c_upper, hS.c_lower]
  omega

/-- The final Kontsevich integral of a Morse knot that follows a Morse knot `J_U` above a level
and a Morse knot `J_L` below it is the product of the final integrals of `J_U` and `J_L` and of
the Kontsevich integral of the hump. -/
theorem finalIntegral_eq_of_isSum (hJ : J.IsMorse) (hJU : JU.IsMorse) (hJL : JL.IsMorse)
    (hM : M.Presents J) (hU : U.Presents JU) (hL : L.Presents JL) (hS : M.IsSum U L p q h) :
    finalIntegral J = integral hump * (finalIntegral JU * finalIntegral JL) := by
  have hc := numCritical_add_two_of_isSum hM hU hL hS
  obtain ⟨a, ha⟩ := even_numCritical hJU
  obtain ⟨b, hb⟩ := even_numCritical hJL
  have h2 := two_le_numCritical hJU
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have e : numCritical J 0 / 2 = a' + b := by omega
  have eU : numCritical JU 0 / 2 = a' + 1 := by omega
  have eL : numCritical JL 0 / 2 = b := by omega
  have hu := Ring.mul_inverse_cancel _ (isUnit_integral hump)
  rw [finalIntegral_knot hJ, finalIntegral_knot hJU, finalIntegral_knot hJL, e, eU, eL,
    integral_eq_mul_of_isSum hJ hJU hJL hM hU hL hS, pow_succ, pow_add]
  linear_combination (-(integral JU * integral JL * Ring.inverse (integral hump) ^ a' *
    Ring.inverse (integral hump) ^ b)) * hu

/-- The normalised Kontsevich integral of a Morse knot that follows a Morse knot `J_U` above a
level and a Morse knot `J_L` below it is the product of the normalised integrals of `J_U` and
`J_L`. -/
theorem normalizedIntegral_eq_mul_of_isSum (hJ : J.IsMorse) (hJU : JU.IsMorse)
    (hJL : JL.IsMorse) (hM : M.Presents J) (hU : U.Presents JU) (hL : L.Presents JL)
    (hS : M.IsSum U L p q h) :
    normalizedIntegral J = normalizedIntegral JU * normalizedIntegral JL := by
  rw [normalizedIntegral_eq_mul_finalIntegral hJ, normalizedIntegral_eq_mul_finalIntegral hJU,
    normalizedIntegral_eq_mul_finalIntegral hJL, finalIntegral_eq_of_isSum hJ hJU hJL hM hU hL hS]
  ring

end Kontsevich

end
