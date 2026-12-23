import Canon.Lemmas.StateIntegral.RationalPhi
import Canon.Published.StateIntegral.FaddeevLog

/-!
# The logarithm of the quantum dilogarithm at a rational point

Faddeev's quantum dilogarithm `Φ_b(z)` is the exponential of an integral over a horizontal line.
`Published.StateIntegral.faddeevLog` is this integral for every `b > 0`. For `b = √(M / N)`, with
positive integers `M` and `N`, and `z = x / (2π√(MN))` it is `StateIntegral.ratExponent`. The two
definitions take the integral over different lines, with no pole of the integrand between them.

## Main results

* `Published.Links.FaddeevLog.ratExponent_eq`: the two integrals agree where they converge.
-/

open Complex StateIntegral
open scoped Real

namespace Published.Links.FaddeevLog

/-- For positive integers `M` and `N` and every `x` with `|Im x| < π (M + N)`, the function
`StateIntegral.ratExponent M N` at `x` is the logarithm `Published.StateIntegral.faddeevLog b` of
Faddeev's quantum dilogarithm at `x / (2π√(MN))`, with `b = √(M / N)`. These `x` are those for which
the point lies in the strip `|Im z| < (b + b⁻¹) / 2`, where the integral converges. -/
theorem ratExponent_eq {M N : ℕ} (hM : 0 < M) (hN : 0 < N) {x : ℂ} (hx : |x.im| < π * (M + N)) :
    ratExponent M N x = Published.StateIntegral.faddeevLog √(M / N) (x / (2 * π * √(M * N))) := by
  have hb := ratB_pos hM hN
  have hm : 0 < min (ratB M N) (ratB M N)⁻¹ := lt_min hb (inv_pos.2 hb)
  have hh : IsPhiHeight (ratB M N) (min (ratB M N) (ratB M N)⁻¹) := by
    have hπ : 1 < π := one_lt_two.trans_le Real.two_le_pi
    refine ⟨hm.ne', ?_, ?_⟩ <;> rw [abs_of_pos hm]
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) hb.le) ?_
      rwa [inv_mul_cancel₀ hb.ne']
    · exact ((div_le_one hb).2 (min_le_left _ _)).trans_lt hπ
  exact integral_phiKernel_height_eq hb (isPhiHeight_default hb) (by positivity) hh hm
    (abs_ratPoint_im_lt hM hN hx)

end Published.Links.FaddeevLog
