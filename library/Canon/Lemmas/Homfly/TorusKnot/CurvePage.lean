/-
The spectral curve of a torus knot in the variables of Brini, Eynard and Mariño.
-/
import Canon.Homfly.TorusKnotCurve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The two forms of the spectral curve of a torus knot

The parameter `s` of `Homfly.TorusKnot.spectralX` is a rescaling of the variable `U` of the
source and `conifoldV l s` is its `V`.

## Main results

* `Homfly.TorusKnot.polynomial_spectralX_iff`: the polynomial equation of `X` and `V`.
* `Homfly.TorusKnot.spectralX_rescale`: `X` in the rescaled variable, and
  `Homfly.TorusKnot.spectralX_framedUnknot` for the framed unknot.
* `Homfly.TorusKnot.spectralX_mirror`, `Homfly.TorusKnot.spectralX_link`: mirror images and links.
* `Homfly.TorusKnot.conifoldV_unknot`: `V` of the mirror curve in its variable.
-/

noncomputable section

namespace Homfly.TorusKnot

/-- The powers of `l` before the two variables `X` are inverse to each other. -/
theorem zpow_sub_mul_zpow_sub (P Q : ℤ) (l : ℂˣ) :
    (l : ℂ) ^ (Q - P) * (l : ℂ) ^ (P - Q) = 1 := by
  rw [← zpow_add₀ l.ne_zero, sub_add_sub_cancel, sub_self, zpow_zero]

/-- **The polynomial form of the curve**: for `l² ≠ 1` the pairs `(X, V)` with `V ≠ l²` and
`V^Q (V - 1)^P = l^(Q - P) X (V - l²)^P` are the values of `spectralX P Q l` and `conifoldV l`. -/
theorem polynomial_spectralX_iff (P Q : ℤ) {l : ℂˣ} (hl : (l : ℂ) ^ 2 ≠ 1) {V : ℂ}
    (hV : V ≠ (l : ℂ) ^ 2) (X : ℂ) :
    V ^ Q * (V - 1) ^ P = (l : ℂ) ^ (Q - P) * X * (V - (l : ℂ) ^ 2) ^ P ↔
      ∃ s, s ≠ 1 ∧ conifoldV l s = V ∧ spectralX P Q l s = X := by
  have hv : V - (l : ℂ) ^ 2 ≠ 0 := sub_ne_zero.2 hV
  have h1 : (1 : ℂ) - (l : ℂ) ^ 2 ≠ 0 := sub_ne_zero.2 hl.symm
  constructor
  · intro h
    have hs : 1 - (V - 1) / (V - (l : ℂ) ^ 2) = (1 - (l : ℂ) ^ 2) / (V - (l : ℂ) ^ 2) := by
      field_simp
      ring
    have hc : conifoldV l ((V - 1) / (V - (l : ℂ) ^ 2)) = V := by
      rw [conifoldV, hs]
      field_simp
      ring
    refine ⟨(V - 1) / (V - (l : ℂ) ^ 2), fun e => ?_, hc, ?_⟩
    · rw [e, sub_self] at hs
      exact div_ne_zero h1 hv hs.symm
    · rw [spectralX, hc, div_zpow, mul_assoc, div_mul_eq_mul_div, mul_comm _ (V ^ Q), h,
        mul_div_cancel_right₀ _ (zpow_ne_zero _ hv)]
      linear_combination X * zpow_sub_mul_zpow_sub P Q l
  · rintro ⟨s, hs, rfl, rfl⟩
    have hs' : 1 - s ≠ 0 := sub_ne_zero.2 hs.symm
    have e : conifoldV l s - 1 = s * (conifoldV l s - (l : ℂ) ^ 2) := by
      rw [conifoldV]
      field_simp
      ring
    rw [spectralX, e, mul_zpow]
    linear_combination -(conifoldV l s ^ Q * s ^ P * (conifoldV l s - (l : ℂ) ^ 2) ^ P) *
      zpow_sub_mul_zpow_sub P Q l

/-- **The curve in the rescaled variable**: for `w ^ P = l ^ (Q - P)` and `s = w U`,
`X = U^P ((1 - l² w U) / (1 - w U))^Q`. -/
theorem spectralX_rescale {P Q : ℤ} {l : ℂˣ} {w : ℂ} (hw : w ^ P = (l : ℂ) ^ (Q - P)) (U : ℂ) :
    spectralX P Q l (w * U) = U ^ P * ((1 - (l : ℂ) ^ 2 * w * U) / (1 - w * U)) ^ Q := by
  rw [spectralX, conifoldV, mul_zpow, hw, ← mul_assoc ((l : ℂ) ^ 2)]
  linear_combination (U ^ P * ((1 - (l : ℂ) ^ 2 * w * U) / (1 - w * U)) ^ Q) *
    zpow_sub_mul_zpow_sub P Q l

/-- **The framed unknot**: for `P = 1`, framing `f` and `s = l^(f - 1) U`,
`X = U ((1 - l^(f + 1) U) / (1 - l^(f - 1) U))^f`. -/
theorem spectralX_framedUnknot (f : ℤ) (l : ℂˣ) (U : ℂ) :
    spectralX 1 f l ((l : ℂ) ^ (f - 1) * U) =
      U * ((1 - (l : ℂ) ^ (f + 1) * U) / (1 - (l : ℂ) ^ (f - 1) * U)) ^ f := by
  rw [spectralX_rescale (by simp), zpow_one, ← zpow_natCast (l : ℂ) 2, ← zpow_add₀ l.ne_zero,
    show ((2 : ℕ) : ℤ) + (f - 1) = f + 1 by push_cast; ring]

/-- **The mirror image**: the curve of `T(P, -Q)` at `l⁻¹` is the one of `T(P, Q)` at `l`. -/
theorem spectralX_mirror (P Q : ℤ) (l : ℂˣ) (s : ℂ) :
    spectralX P (-Q) l⁻¹ ((l : ℂ) ^ 2 * s) = spectralX P Q l s := by
  have hl : (l : ℂ) ≠ 0 := l.ne_zero
  have hV : conifoldV l⁻¹ ((l : ℂ) ^ 2 * s) = (conifoldV l s)⁻¹ := by
    rw [conifoldV, conifoldV, inv_div, Units.val_inv_eq_inv_val, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hl, one_pow, one_mul]
  have hp : ((l : ℂ)⁻¹) ^ (P - -Q) * ((l : ℂ) ^ 2) ^ P = (l : ℂ) ^ (P - Q) := by
    rw [inv_zpow', ← zpow_natCast (l : ℂ) 2, ← zpow_mul, ← zpow_add₀ hl]
    congr 1
    push_cast
    ring
  rw [spectralX, spectralX, hV, inv_zpow', neg_neg, mul_zpow, Units.val_inv_eq_inv_val, ← mul_assoc,
    hp]

/-- **Torus links**: for `L` parallel components `X` is the power `L`. -/
theorem spectralX_link (L P Q : ℤ) (l : ℂˣ) (s : ℂ) :
    spectralX (L * P) (L * Q) l s = spectralX P Q l s ^ L := by
  rw [spectralX, spectralX, mul_zpow, mul_zpow, ← mul_sub, mul_comm L, mul_comm L, mul_comm L,
    zpow_mul, zpow_mul, zpow_mul]

/-- **The unknot on the mirror curve**: at `s = U / c` and `l = c` the function is
`(1 - c U) / (1 - c⁻¹ U)`. -/
theorem conifoldV_unknot (c : ℂˣ) (U : ℂ) :
    conifoldV c ((c : ℂ)⁻¹ * U) = (1 - (c : ℂ) * U) / (1 - (c : ℂ)⁻¹ * U) := by
  have hc : (c : ℂ) ≠ 0 := c.ne_zero
  rw [conifoldV]
  congr 2
  field_simp

/-- Some values: the point over `0` and the point over `-1` at `l = 2`. -/
theorem conifoldV_values (l : ℂˣ) :
    conifoldV l 0 = 1 ∧ conifoldV (Units.mk0 2 two_ne_zero) (-1) = 5 / 2 := by
  constructor <;> norm_num [conifoldV]

end Homfly.TorusKnot
