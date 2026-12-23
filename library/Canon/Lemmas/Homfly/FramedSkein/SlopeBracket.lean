/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homfly.FramedSkein.CurveFamily
import Canon.Lemmas.Homfly.FramedSkein.SlopeFamily

/-!
# The bracket of the slope power sums

For `s` of infinite order the elements `P_x` of the skein algebra of the torus satisfy
`[P_x, P_y] = (s^D - s^(-D)) P_(x+y)`, `D = det x y`: they are the elements with this bracket over
a ring of coefficients.

## Main results

* `Homfly.TorusAlgebra.satisfiesBracket_slopeFamily`: the bracket of the family of the `P_x`.
* `Homfly.TorusAlgebra.IsSlopePowerSum.commutator`: the bracket.
-/

noncomputable section

open EllipticHall Homfly Homfly.TorusAlgebra

variable {K : Type*} [Field K] {v s : Kˣ} {P : ℤ × ℤ → TorusAlgebra v s}
  (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) (h0 : P 0 = 0)
  (hP : ∀ x, x ≠ 0 → IsSlopePowerSum v s x (P x))

include hs h0 hP in
/-- The elements `P_x` are the family of curves. -/
theorem Supplements.isCurveFamily_slopeFamily : IsCurveFamily s P where
  zero := h0
  smul γ k hk := by
    have hgen : ∀ j : ℕ, 0 < j → (s : K) ^ (2 * j) ≠ 1 := fun j hj h =>
      hs (2 * j : ℕ) (by omega) (Units.ext (by rw [zpow_natCast]; simpa using h))
    rw [← eq_slopeFamily hP ⟨fun j hj _ => hgen j hj, γ, k, hk, rfl, rfl⟩, FramedAnnulus.powerSum,
      map_smul, smul_inv_smul₀ (FramedAnnulus.qInt_ne_zero_of_pow_ne_one hk (hgen k hk))]

namespace Homfly.TorusAlgebra

include hs h0 hP in
/-- The bracket of all pairs. -/
theorem satisfiesBracket_slopeFamily (x y : ℤ × ℤ) :
    SatisfiesBracket s P x y :=
  (Supplements.isCurveFamily_slopeFamily hs h0 hP).satisfiesBracket rfl
    (fun _ hn => (qDiff_ne_zero s hs hn).isUnit) x y

include hs in
/-- **The bracket of the slope power sums**: `[P_x, P_y] = (s^D - s^(-D)) P_(x+y)`, `D = det x y`,
the right side being `0` for opposite vectors. -/
theorem IsSlopePowerSum.commutator {x y : ℤ × ℤ} {A B : TorusAlgebra v s}
    (hA : IsSlopePowerSum v s x A) (hB : IsSlopePowerSum v s y B) :
    (x + y = 0 → A * B = B * A) ∧
      ∀ S : TorusAlgebra v s, IsSlopePowerSum v s (x + y) S →
        A * B - B * A =
          (((s ^ (x.1 * y.2 - x.2 * y.1) : Kˣ) : K) -
            ((s ^ (-(x.1 * y.2 - x.2 * y.1)) : Kˣ) : K)) • S := by
  obtain ⟨P, h0, hP⟩ := exists_slopeFamily (v := v) hs
  exact commutator_of_slopeFamily hP (satisfiesBracket_slopeFamily hs h0 hP) x y hA hB

end Homfly.TorusAlgebra
