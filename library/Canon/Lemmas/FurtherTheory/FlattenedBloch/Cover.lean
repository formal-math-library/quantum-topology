/-
Flattenings as the points of a cover, read by their log-parameters.
-/
import Canon.Lemmas.FurtherTheory.FlattenedBloch.Relation

/-!
# Flattenings and their log-parameters

The shape of a flattening is a function of its first two log-parameters, so the log-parameters
determine the flattening. The triples that occur are those of three logarithms of `z`,
`1 / (1 - z)` and `1 - 1 / z`, each moved by half periods, with sum zero.

## Main results

* `FurtherTheory.FlattenedBlochGroup.shape_eq`: the shape in the log-parameters.
* `FurtherTheory.FlattenedBlochGroup.logParam_injective`.
* `FurtherTheory.FlattenedBlochGroup.range_logParam`: the triples of log-parameters.
-/

namespace FurtherTheory.FlattenedBlochGroup

open FlattenedBloch Complex

open scoped Real

/-- A half period doubled is a period. -/
theorem exp_two_mul_half_period (w : ℂ) (n : ℤ) :
    exp (2 * (w + n * π * I)) = exp w ^ 2 := by
  rw [show 2 * (w + n * π * I) = 2 * w + n * (2 * π * I) by ring, exp_add,
    exp_int_mul_two_pi_mul_I, mul_one, two_mul, exp_add, sq]

/-- The squares of the exponentials of the first two log-parameters. -/
theorem exp_two_mul_logParam (F : Flattening) : exp (2 * F.logParam 0) = F.z.1 ^ 2 ∧
    exp (-(2 * F.logParam 1)) = (1 - F.z.1) ^ 2 := by
  constructor
  · show exp (2 * (log F.z.1 + F.p * π * I)) = _
    rw [exp_two_mul_half_period, exp_log F.z.2.1]
  · show exp (-(2 * (-log (1 - F.z.1) + F.q * π * I))) = _
    rw [show -(2 * (-log (1 - F.z.1) + F.q * π * I)) =
      2 * (log (1 - F.z.1) + (-F.q : ℤ) * π * I) by push_cast; ring, exp_two_mul_half_period,
      exp_log (sub_ne_zero.2 F.z.2.2.symm)]

/-- The shape of a flattening in its first two log-parameters. -/
theorem shape_eq (F : Flattening) :
    F.z.1 = (1 + exp (2 * F.logParam 0) - exp (-(2 * F.logParam 1))) / 2 := by
  rw [(exp_two_mul_logParam F).1, (exp_two_mul_logParam F).2]
  ring

/-- A flattening is determined by its log-parameters. -/
theorem logParam_injective : Function.Injective Flattening.logParam := by
  rintro ⟨z, p, q⟩ ⟨z', p', q'⟩ h
  obtain rfl : z = z' := Subtype.ext ((shape_eq ⟨z, p, q⟩).trans (by rw [h, ← shape_eq]))
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp only [Flattening.logParam, Matrix.cons_val, add_right_inj, mul_assoc] at h₀ h₁
  rw [Int.cast_injective (mul_right_cancel₀ hπ h₀), Int.cast_injective (mul_right_cancel₀ hπ h₁)]

/-- The log-parameters of the flattenings are the triples with sum zero of logarithms of `z`,
`1 / (1 - z)` and `1 - 1 / z`, each moved by half periods. -/
theorem range_logParam : Set.range Flattening.logParam = {w | ∃ (z : PreBloch.Shape) (p q r : ℤ),
    w 0 = log z.1 + p * π * I ∧ w 1 = log (1 / (1 - z.1)) + q * π * I ∧
      w 2 = log (1 - 1 / z.1) + r * π * I ∧ w 0 + w 1 + w 2 = 0} := by
  have hone : ∀ z : PreBloch.Shape, ∃ n : ℤ, -log (1 - z.1) = log (1 / (1 - z.1)) + n * π * I :=
    fun z => exists_eq_log_add (by
      rw [exp_neg, exp_log (sub_ne_zero.2 z.2.2.symm), one_div])
  ext w
  constructor
  · rintro ⟨⟨z, p, q⟩, rfl⟩
    obtain ⟨n, hn⟩ := hone z
    obtain ⟨m, hm⟩ := exists_eq_log_add (w := log (1 - z.1) - log z.1 + π * I)
      (c := 1 - 1 / z.1) (by
        have hz := z.2.1
        rw [exp_add, exp_sub, exp_log hz, exp_log (sub_ne_zero.2 z.2.2.symm), exp_pi_mul_I]
        field_simp
        ring)
    refine ⟨z, p, q + n, m - 1 - p - q, rfl, ?_, ?_, ?_⟩ <;>
      simp only [Flattening.logParam, Matrix.cons_val] <;> push_cast
    · linear_combination hn
    · linear_combination hm
    · ring
  · rintro ⟨z, p, q, r, h₀, h₁, -, h⟩
    obtain ⟨n, hn⟩ := hone z
    refine ⟨⟨z, p, q - n⟩, funext fun i => ?_⟩
    have e₀ : (⟨z, p, q - n⟩ : Flattening).logParam 0 = w 0 := h₀.symm
    have e₁ : (⟨z, p, q - n⟩ : Flattening).logParam 1 = w 1 := by
      rw [h₁]
      simp only [Flattening.logParam, Matrix.cons_val]
      push_cast
      linear_combination hn
    fin_cases i
    · exact e₀
    · exact e₁
    · show -(⟨z, p, q - n⟩ : Flattening).logParam 0 - (⟨z, p, q - n⟩ : Flattening).logParam 1 = w 2
      rw [e₀, e₁]
      linear_combination -h

end FurtherTheory.FlattenedBlochGroup
