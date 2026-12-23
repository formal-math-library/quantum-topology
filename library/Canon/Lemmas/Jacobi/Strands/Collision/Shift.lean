/-
Slope systems whose affine functions are moved by a small parameter.
-/
import Canon.Lemmas.Jacobi.Strands.SlopeSystem
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Sign.Basic

/-!
# Moving the constants of a slope system

When the lines move apart or together at the rate `s` only the constants of the affine functions
change.  So the matrix of the system does not depend on `s` and the solution is affine in `s`.
The sign of any affine function of the solution is therefore constant for small `s > 0`, and is
the sign of the first of its two coefficients that is not zero.

## Main definitions

* `Jacobi.Strands.SlopeSystem.shift`: the moved system.
* `Jacobi.Strands.SlopeSystem.drift`: the velocity of its solution in the parameter.
* `Jacobi.Strands.leadSign`: the sign for small positive parameter.

## Main results

* `Jacobi.Strands.SlopeSystem.solve_shift`
* `Jacobi.Strands.SlopeSystem.eventually_sign_shift`

This file contains lemmas and auxiliary definitions only.
-/

open Filter Topology

noncomputable section

namespace Jacobi.Strands

/-- The sign of `x + s * y` for small positive `s`. -/
def leadSign (x y : ℝ) : SignType := if x = 0 then SignType.sign y else SignType.sign x

/-- The leading sign of a nonzero value is its sign. -/
theorem leadSign_of_ne_zero {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    leadSign x y = SignType.sign x := if_neg hx

/-- The leading sign at zero is the sign of the rate. -/
theorem leadSign_zero (y : ℝ) : leadSign 0 y = SignType.sign y := if_pos rfl

/-- For small positive `s` the sign of `x + s * y` is the leading sign. -/
theorem eventually_sign_eq_leadSign (x y : ℝ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, SignType.sign (x + s * y) = leadSign x y := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine eventually_nhdsWithin_of_forall fun s hs => ?_
    rw [leadSign_zero, zero_add, sign_mul, sign_pos (Set.mem_Ioi.1 hs), one_mul]
  · have h : Tendsto (fun s : ℝ => x + s * y) (𝓝[>] 0) (𝓝 x) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have : Continuous fun s : ℝ => x + s * y := by fun_prop
      simpa using this.tendsto 0
    rw [leadSign_of_ne_zero hx]
    rcases lt_or_gt_of_ne hx with hx' | hx'
    · filter_upwards [h.eventually_lt_const hx'] with s hs
      rw [sign_neg hs, sign_neg hx']
    · filter_upwards [h.eventually_const_lt hx'] with s hs
      rw [sign_pos hs, sign_pos hx']

variable {H : Type*} [Fintype H] [DecidableEq H]

namespace SlopeSystem

variable (S : SlopeSystem H) (a b : H → ℝ)

/-- The system with the constants of the numerators moved by `s • a` and those of the denominators
by `s • b`. -/
def shift (s : ℝ) : SlopeSystem H where
  num h := S.num h + AffineMap.const ℝ (H → ℝ) (s * a h)
  den h := S.den h + AffineMap.const ℝ (H → ℝ) (s * b h)

omit [Fintype H] [DecidableEq H] in
/-- A numerator of the moved system. -/
@[simp] theorem shift_num (s : ℝ) (h : H) (x : H → ℝ) :
    (S.shift a b s).num h x = S.num h x + s * a h := rfl

omit [Fintype H] [DecidableEq H] in
/-- A denominator of the moved system. -/
@[simp] theorem shift_den (s : ℝ) (h : H) (x : H → ℝ) :
    (S.shift a b s).den h x = S.den h x + s * b h := rfl

omit [Fintype H] in
/-- The matrix does not depend on the parameter. -/
@[simp] theorem matrix_shift (s : ℝ) (u : H → ℝ) : (S.shift a b s).matrix u = S.matrix u := by
  ext i j
  simp [matrix, shift]

/-- The velocity in the parameter of the configuration with slopes `u`. -/
def drift (u : H → ℝ) : H → ℝ := (S.matrix u)⁻¹.mulVec fun i => u i * b i - a i

/-- The solution of the moved system is affine in the parameter. -/
theorem solve_shift (s : ℝ) (u : H → ℝ) :
    (S.shift a b s).solve u = S.solve u + s • S.drift a b u := by
  have e : (S.shift a b s).target u = S.target u + s • fun i => u i * b i - a i := by
    funext i
    simp only [target, shift_num, shift_den, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [solve, matrix_shift, e, Matrix.mulVec_add, Matrix.mulVec_smul]
  rfl

omit [Fintype H] [DecidableEq H] in
/-- An affine function along a line. -/
theorem affine_add_smul (f : (H → ℝ) →ᵃ[ℝ] ℝ) (x v : H → ℝ) (s : ℝ) :
    f (x + s • v) = f x + s * f.linear v := by
  have e : f (x + s • v) = f.linear (s • v) + f x := by
    rw [add_comm x, ← vadd_eq_add, f.map_vadd, vadd_eq_add]
  rw [e, map_smul, smul_eq_mul, add_comm]

/-- The leading sign of an affine function with a moving constant at the solution. -/
def solveSign (f : (H → ℝ) →ᵃ[ℝ] ℝ) (c : ℝ) (u : H → ℝ) : SignType :=
  leadSign (f (S.solve u)) (f.linear (S.drift a b u) + c)

/-- For small positive parameters the sign of an affine function with moving constant at the
solution is its leading sign. -/
theorem eventually_sign_shift (f : (H → ℝ) →ᵃ[ℝ] ℝ) (c : ℝ) (u : H → ℝ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      SignType.sign (f ((S.shift a b s).solve u) + s * c) = S.solveSign a b f c u := by
  filter_upwards [eventually_sign_eq_leadSign (f (S.solve u))
    (f.linear (S.drift a b u) + c)] with s hs
  rw [solve_shift, affine_add_smul, solveSign, ← hs]
  congr 1
  ring

end SlopeSystem

end Jacobi.Strands

end
