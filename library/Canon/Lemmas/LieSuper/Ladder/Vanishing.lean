import Canon.Lemmas.Jacobi.VogelElement
import Canon.Lemmas.LieSuper.Ladder.Character
import Canon.Lemmas.LieSuper.Ladder.Values
import Canon.Lemmas.LieSuper.Ladder.Tensor

/-!
# The character of Vogel's element on simple Lie superalgebras

The element `Jacobi.Lambda.vogelU` of Vogel's algebra `Λ` is, up to the factor `3¹¹`, Vogel's
polynomial `Jacobi.vogelPoly` in the triangle `t` and the ladders `x₃`, `x₅`. On a simple
metrized Lie superalgebra over an algebraically closed field of characteristic zero the character
of `t` is half the ratio of the Killing form to the form, and the characters of the ladders are
the ladder values. So the character of `vogelU` vanishes on the Lie superalgebras with Vogel
parameters `a`, `b`, `c` such that `a + b = 0`, `b + 2 a = 0` or `c = 2 (a + b)`, and on those
whose ladder value for three rungs is `4 t³` or `7 t³ / 3`; it does not vanish when the Killing
form is zero and the ladder values for three and five rungs are `-9 s³` and `-63 s⁵` with
`s ≠ 0`.

## Main results

* `Jacobi.Lambda.vogelPoly_eq_mul_vogelU`: `vogelPoly t x₃ x₅ = 3¹¹ vogelU` in `Λ`.
* `LieSuperalgebraB.vogelCharacter_vogelU_eq_zero_of_parameters`,
  `LieSuperalgebraB.vogelCharacter_vogelU_eq_zero_of_ladder`,
  `LieSuperalgebraB.vogelCharacter_vogelU_ne_zero`: the character of `vogelU` from the
  characters of the two ladders.
* `LieSuperalgebraB.HasLadderValue.vogelCharacter_X`: the character of a ladder.
* `LieSuperalgebraB.HasVogelParameters.vogelCharacter_vogelU`,
  `LieSuperalgebraB.HasLadderValue.vogelCharacter_vogelU`: the character of `vogelU` from
  Vogel parameters and from ladder values.
-/

namespace Jacobi

namespace Lambda

/-- Three times the element `W` of `Λ` is the polynomial `vogelW` in `t` and `x₃`. -/
theorem three_mul_W : 3 * W = vogelW T (X 3) := by
  have hr : (3 : Lambda) * algebraMap ℚ Lambda (2 / 3) = 2 := by
    rw [← map_ofNat (algebraMap ℚ Lambda) 3, ← map_mul,
      show (3 : ℚ) * (2 / 3) = 2 by norm_num, map_ofNat]
  rw [W, vogelW, Algebra.smul_def]
  linear_combination (4 * T ^ 3 - X 3) * hr

/-- Nine times the element `S` of `Λ` is the polynomial `vogelS` in `t`, `x₃` and `x₅`. -/
theorem nine_mul_S : 9 * S = vogelS T (X 3) (X 5) := by
  have hr : (3 : Lambda) * algebraMap ℚ Lambda (2 / 3) = 2 := by
    rw [← map_ofNat (algebraMap ℚ Lambda) 3, ← map_mul,
      show (3 : ℚ) * (2 / 3) = 2 by norm_num, map_ofNat]
  have hr' : (2 : Lambda) * algebraMap ℚ Lambda (17 / 2) = 17 := by
    rw [← map_ofNat (algebraMap ℚ Lambda) 2, ← map_mul,
      show (2 : ℚ) * (17 / 2) = 17 by norm_num, map_ofNat]
  rw [S, vogelS, ← three_mul_W, Algebra.smul_def, Algebra.smul_def]
  linear_combination
    (3 * (X 5 - 12 * T ^ 5) + 3 * algebraMap ℚ Lambda (17 / 2) * (T ^ 2 * W)) * hr +
      3 * (T ^ 2 * W) * hr'

/-- Vogel's polynomial in the triangle and the ladders with three and five rungs is `3¹¹` times
the element `vogelU` of `Λ`. -/
theorem vogelPoly_eq_mul_vogelU : vogelPoly T (X 3) (X 5) = 3 ^ 11 * vogelU :=
  vogelPoly_eq_mul three_mul_W nine_mul_S

end Lambda

end Jacobi

namespace LieSuperalgebraB

open Jacobi

variable {K : Type*} [Field K] [IsAlgClosed K] [Algebra ℚ K] {L : Type*}
  [AddCommGroup L] [Module K L] [FiniteDimensional K L] {g : LieSuperalgebraB K L}
  {B : LinearMap.BilinForm K L}

/-- For a simple metrized Lie superalgebra, `3¹¹` times the character of `vogelU` is Vogel's
polynomial in the characters of the triangle and of the ladders with three and five rungs. -/
theorem three_pow_mul_vogelCharacter_vogelU (h : g.IsMetrized B) (hs : g.IsSimple) :
    3 ^ 11 * g.vogelCharacter B Lambda.vogelU =
      vogelPoly (g.vogelCharacter B Lambda.T) (g.vogelCharacter B (Lambda.X 3))
        (g.vogelCharacter B (Lambda.X 5)) := by
  obtain ⟨χ, hχ⟩ := exists_ringHom_vogelCharacter_of_isSimple h hs
  rw [← vogelCharacter_vogelPoly h hs, Lambda.vogelPoly_eq_mul_vogelU, ← hχ, ← hχ, map_mul, map_pow,
    map_ofNat]

/-- The character of `vogelU` vanishes as soon as Vogel's polynomial in the characters of the
triangle and of the two ladders does. -/
theorem vogelCharacter_vogelU_eq_zero_of_vogelPoly (h : g.IsMetrized B) (hs : g.IsSimple)
    (h0 : vogelPoly (g.vogelCharacter B Lambda.T) (g.vogelCharacter B (Lambda.X 3))
      (g.vogelCharacter B (Lambda.X 5)) = 0) :
    g.vogelCharacter B Lambda.vogelU = 0 := by
  have : CharZero K := algebraRat.charZero K
  rw [← three_pow_mul_vogelCharacter_vogelU h hs] at h0
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ three_ne_zero)

/-- The character of `vogelU` vanishes on the families: for a simple metrized Lie superalgebra
with Vogel parameters `a`, `b`, `c` on which the characters of the ladders with three and five
rungs are the ladder values of the parameters, and `a + b = 0` (the family `sl`), `b + 2 a = 0`
(the family `osp`) or `c = 2 (a + b)` (the exceptional Lie algebras). -/
theorem vogelCharacter_vogelU_eq_zero_of_parameters (h : g.IsMetrized B) (hs : g.IsSimple)
    {a b c : K} (hv : g.HasVogelParameters B a b c)
    (h3 : g.vogelCharacter B (Lambda.X 3) =
      ladderConst (a + b + c) (-(a + b + c)) (a * b + b * c + c * a) (-(a * b * c))
        (a * b * c) 3)
    (h5 : g.vogelCharacter B (Lambda.X 5) =
      ladderConst (a + b + c) (-(a + b + c)) (a * b + b * c + c * a) (-(a * b * c))
        (a * b * c) 5)
    (habc : a + b = 0 ∨ b + 2 * a = 0 ∨ c = 2 * (a + b)) :
    g.vogelCharacter B Lambda.vogelU = 0 := by
  have hT := vogelCharacter_eq_of_val_eq_triangle h hs hv.1 Lambda.T Lambda.val_T
  have h0 := vogelCharacter_vogelPoly_eq_zero_of_parameters h hs hT h3 h5 habc
  rw [vogelCharacter_vogelPoly h hs] at h0
  exact vogelCharacter_vogelU_eq_zero_of_vogelPoly h hs h0

/-- The character of `vogelU` vanishes on a simple metrized Lie superalgebra whose Killing form
is `2 t` times the form and on which the character of the ladder with three rungs is `4 t³`
(the case of `G(3)`) or `7 t³ / 3` (the case of `F(4)`). -/
theorem vogelCharacter_vogelU_eq_zero_of_ladder (h : g.IsMetrized B) (hs : g.IsSimple) {t : K}
    (ht : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 2 * t * B x y)
    (h3 : g.vogelCharacter B (Lambda.X 3) = 4 * t ^ 3 ∨
      g.vogelCharacter B (Lambda.X 3) = 7 / 3 * t ^ 3) :
    g.vogelCharacter B Lambda.vogelU = 0 := by
  have hT := vogelCharacter_eq_of_val_eq_triangle h hs ht Lambda.T Lambda.val_T
  refine vogelCharacter_vogelU_eq_zero_of_vogelPoly h hs ?_
  rw [← vogelCharacter_vogelPoly h hs]
  rcases h3 with h3 | h3
  · exact vogelCharacter_vogelPoly_eq_zero_of_eq_four_mul h hs hT h3 _
  · exact vogelCharacter_vogelPoly_eq_zero_of_three_mul_eq h hs hT h3 _

/-- The character of `vogelU` does not vanish on a simple metrized Lie superalgebra whose
Killing form is zero and on which the characters of the ladders with three and five rungs are
`-9 s³` and `-63 s⁵` with `s ≠ 0`: the case of `D(2,1;2)`. -/
theorem vogelCharacter_vogelU_ne_zero (h : g.IsMetrized B) (hs : g.IsSimple)
    (ht : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 0) {s : K} (hs0 : s ≠ 0)
    (h3 : g.vogelCharacter B (Lambda.X 3) = -9 * s ^ 3)
    (h5 : g.vogelCharacter B (Lambda.X 5) = -63 * s ^ 5) :
    g.vogelCharacter B Lambda.vogelU ≠ 0 := by
  have ht' : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 2 * 0 * B x y := by
    intro x y
    rw [ht, mul_zero, zero_mul]
  have hT := vogelCharacter_eq_of_val_eq_triangle h hs ht' Lambda.T Lambda.val_T
  have hne := vogelCharacter_vogelPoly_ne_zero h hs hs0 hT h3 h5
  rw [vogelCharacter_vogelPoly h hs, ← three_pow_mul_vogelCharacter_vogelU h hs] at hne
  exact right_ne_zero_of_mul hne

section Ladder

/-- **The character of the ladder.** For a simple metrized Lie superalgebra of finite dimension
over an algebraically closed field, a ladder value for `k` rungs is the character of Vogel's
`x_k`. -/
theorem HasLadderValue.vogelCharacter_X (h : g.IsMetrized B) (hs : g.IsSimple) {k : ℕ} {c : K}
    (hc : g.HasLadderValue B k c) : g.vogelCharacter B (Lambda.X k) = c :=
  hc.vogelCharacter_eq h hs (Lambda.X k) fun _ w a => diagramTensor_vogelX h w k a

/-- **Vogel's element on the families.** The character of `vogelU` vanishes on a simple metrized
Lie superalgebra with Vogel parameters `a`, `b`, `c` such that `a + b = 0` (the family `sl`),
`b + 2 a = 0` (the family `osp`) or `c = 2 (a + b)` (the exceptional Lie algebras). -/
theorem HasVogelParameters.vogelCharacter_vogelU (h : g.IsMetrized B) (hs : g.IsSimple)
    {a b c : K} (hv : g.HasVogelParameters B a b c)
    (habc : a + b = 0 ∨ b + 2 * a = 0 ∨ c = 2 * (a + b)) :
    g.vogelCharacter B Lambda.vogelU = 0 := by
  have : CharZero K := algebraRat.charZero K
  exact vogelCharacter_vogelU_eq_zero_of_parameters h hs hv
    ((hv.hasLadderValue h hs 3).vogelCharacter_X h hs)
    ((hv.hasLadderValue h hs 5).vogelCharacter_X h hs) habc

/-- **Vogel's element on `G(3)` and `F(4)`.** The character of `vogelU` vanishes on a simple
metrized Lie superalgebra whose Killing form is `2 t` times the form and whose ladder value for
three rungs is `4 t³` or `7 t³ / 3`. -/
theorem HasLadderValue.vogelCharacter_vogelU (h : g.IsMetrized B) (hs : g.IsSimple) {t c : K}
    (ht : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 2 * t * B x y)
    (hc : g.HasLadderValue B 3 c) (hct : c = 4 * t ^ 3 ∨ c = 7 / 3 * t ^ 3) :
    g.vogelCharacter B Lambda.vogelU = 0 := by
  refine vogelCharacter_vogelU_eq_zero_of_ladder h hs ht ?_
  rw [hc.vogelCharacter_X h hs]
  exact hct

end Ladder

end LieSuperalgebraB
