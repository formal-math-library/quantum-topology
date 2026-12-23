/-
Left and right collapses of a gap are told apart.
-/
import Canon.ConformalNet.Adjunction

/-!
# The two sides of a collapse

A left collapse of a gap maps its right end to zero, a right collapse its left end. So no function
is both.

## Main results

* `FurtherNotions.ConformalNets.not_isRightCollapse_of_isLeftCollapse`: the two are told apart.
-/

open ConformalNet.Sector

namespace FurtherNotions.ConformalNets

/-- **No function is a left and a right collapse of a gap.** -/
theorem not_isRightCollapse_of_isLeftCollapse {Φ : ℝ → ℝ} (h : IsLeftCollapse Φ) :
    ¬IsRightCollapse Φ := fun h' => by
  obtain ⟨-, hd, ε, hε, -, hΦ⟩ := h
  obtain ⟨-, -, ε', hε', -, hΦ'⟩ := h'
  have h₁ := hΦ (1 / 3) (by linarith)
  have h₂ : -Φ (-(1 / 3)) = 1 / 3 - 1 / 3 := hΦ' (1 / 3) (by linarith)
  have h₃ := strictMono_of_deriv_pos hd (show -(1 / 3 : ℝ) < 1 / 3 by norm_num)
  linarith

end FurtherNotions.ConformalNets
