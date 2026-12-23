/-
A family of quaternionic representations of the integers with two branches.
-/
import Canon.Lemmas.Goldman.LieGroup.UnitsCurve
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Quaternion
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# A switching family of representations of `ℤ` in `ℍˣ`

For positive parameter `y` the generator goes to `1 + (y - 1) i`, for the others to `1 + k`; the
two branches see different adjoint actions.

## Main definitions

* `Goldman.QuaternionSwitch.family`: the family.
* `Goldman.QuaternionSwitch.genI`, `Goldman.QuaternionSwitch.turn`: the velocity `i` at `1` and
  the value `1 + k` at `-1`.
-/

open scoped Manifold ContDiff Topology Quaternion

noncomputable section

namespace Goldman.QuaternionSwitch

/-- The quaternion `i`. -/
def genI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

theorem genI_re : genI.re = 0 := rfl

/-- The quaternion `j`. -/
def genJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- The quaternion `1 + k`, whose conjugation turns `i` into `j`. -/
def turn : ℍ[ℝ] := ⟨1, 0, 0, 1⟩

theorem value_ne_zero (y : ℝ) : 1 + (y - 1) • genI ≠ (0 : ℍ[ℝ]) := fun h => by
  have h' : (1 + (y - 1) • genI).re = (0 : ℍ[ℝ]).re := by rw [h]
  simp [genI_re] at h'

theorem turn_ne_zero : turn ≠ (0 : ℍ[ℝ]) := fun h => by
  simpa [turn] using congrArg QuaternionAlgebra.re h

/-- The value at the generator. -/
def value (y : ℝ) : ℍ[ℝ]ˣ :=
  if 0 < y then Units.mk0 _ (value_ne_zero y) else Units.mk0 _ turn_ne_zero

/-- The family of representations. -/
def family (x : EuclideanSpace ℝ (Fin 1)) : Multiplicative ℤ →* ℍ[ℝ]ˣ :=
  zpowersHom _ (value (x 0))

/-- The parameter `1`. -/
def point : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

/-- The value at the generator at the parameter `1` is the identity. -/
theorem family_point_gen : family point (Multiplicative.ofAdd 1) = 1 := by
  ext : 1
  simp [family, point, value]

/-- The value at the generator at the parameter `-1` is `1 + k`. -/
theorem family_neg_point_gen :
    ((family (-point) (Multiplicative.ofAdd 1) : ℍ[ℝ]ˣ) : ℍ[ℝ]) = turn := by
  simp [family, point, value, show ¬ (1 : ℝ) < 0 by norm_num]

/-- The velocity at the parameter `1` is `i`. -/
theorem mfderiv_family : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ])
    (fun t : ℝ => family (point + t • EuclideanSpace.single 0 1) (Multiplicative.ofAdd 1) *
      (family (point + (0 : ℝ) • EuclideanSpace.single 0 1) (Multiplicative.ofAdd 1))⁻¹) 0 (1 : ℝ) =
      genI := by
  refine Units.mfderiv_curve_apply_one ?_
  have h : HasDerivAt (fun t : ℝ => (1 : ℍ[ℝ]) + t • genI) genI 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const genI).const_add (1 : ℍ[ℝ])
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
  have ht' : 0 < 1 + t := by rw [Set.mem_Ioi] at ht; linarith
  rw [zero_smul, add_zero, family_point_gen, inv_one, mul_one]
  simp [family, point, value, ht']

/-- Conjugation by `1 + k` turns `i` into `j`, so the `i`-coordinate of the result is `0`. -/
theorem turn_conj_imI : (turn * genI * turn⁻¹).imI = 0 := by
  have hr : turn.re = 1 ∧ turn.imI = 0 ∧ turn.imJ = 0 ∧ turn.imK = 1 := ⟨rfl, rfl, rfl, rfl⟩
  have hi : genI.imI = 1 ∧ genI.imJ = 0 ∧ genI.imK = 0 := ⟨rfl, rfl, rfl⟩
  have hj : genJ.re = 0 ∧ genJ.imI = 0 ∧ genJ.imJ = 1 ∧ genJ.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have h : turn * genI = genJ * turn := by ext <;> simp [hr, hi, hj, genI_re]
  rw [h, mul_inv_cancel_right₀ turn_ne_zero, hj.2.1]

end Goldman.QuaternionSwitch
