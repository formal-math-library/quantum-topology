/-
A path of three points whose form has the coefficients one and the time.
-/
import Canon.KZ.Holonomy
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Three points on two circles

An example for the transport of the Knizhnik–Zamolodchikov connection with two operators that do not
commute: the coefficients of the form are `1` and the time.

## Main results

* `Published2.KZ.pullbackCoeff_twoCircles_fst`, `Published2.KZ.pullbackCoeff_twoCircles_snd`: the
  coefficients of the form.
* `Published2.KZ.sum_twoCircles`: the sum of the iterated integrals of two factors.
-/

namespace Published2.KZ

/-- Three points: the first turns round the second at constant speed, the third at a growing
speed. -/
noncomputable def twoCircles (s : ℝ) : Fin 3 → ℂ :=
  ![Complex.exp (2 * Real.pi * Complex.I * s), 0,
    -2 * Complex.exp (2 * Real.pi * Complex.I * (s ^ 2 / 2))]

/-- The operators of the first and second and of the second and third point are the two matrix
units outside the diagonal. -/
def twoUnits (p : {p : Fin 3 × Fin 3 // p.1 < p.2}) : Matrix (Fin 2) (Fin 2) ℂ :=
  if p.1 = (0, 1) then !![0, 1; 0, 0] else if p.1 = (1, 2) then !![0, 0; 1, 0] else 0

private theorem deriv_twoCircles (s : ℝ) : deriv twoCircles s =
    ![Complex.exp (2 * Real.pi * Complex.I * s) * (2 * Real.pi * Complex.I * 1), 0,
      -2 * (Complex.exp (2 * Real.pi * Complex.I * (s ^ 2 / 2)) *
        (2 * Real.pi * Complex.I * s))] := by
  have he : ∀ {g : ℝ → ℂ} {g' : ℂ}, HasDerivAt g g' s →
      HasDerivAt (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * g t))
        (Complex.exp (2 * Real.pi * Complex.I * g s) * (2 * Real.pi * Complex.I * g')) s :=
    fun h => (h.const_mul _).cexp
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := (hasDerivAt_id s).ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2 / 2) (s : ℂ) s := by
    simpa using (h1.pow 2).div_const 2
  exact (hasDerivAt_pi.2 fun i => by
    fin_cases i
    · exact he h1
    · exact hasDerivAt_const s (0 : ℂ)
    · exact (he h2).const_mul (-2)).deriv

/-- The coefficient of the form for the first and second point is `1`. -/
theorem pullbackCoeff_twoCircles_fst :
    _root_.KZ.pullbackCoeff 3 twoCircles ⟨(0, 1), by decide⟩ = fun _ => 1 := by
  funext s
  rw [_root_.KZ.pullbackCoeff, deriv_twoCircles]
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((Complex.exp (2 * Real.pi * Complex.I * s) *
    (2 * Real.pi * Complex.I * 1) - 0) / (Complex.exp (2 * Real.pi * Complex.I * s) - 0)) = 1
  rw [sub_zero, sub_zero, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _), mul_one,
    inv_mul_cancel₀ Complex.two_pi_I_ne_zero]

/-- The coefficient of the form for the second and third point is the time. -/
theorem pullbackCoeff_twoCircles_snd :
    _root_.KZ.pullbackCoeff 3 twoCircles ⟨(1, 2), by decide⟩ = fun s : ℝ => (s : ℂ) := by
  funext s
  have h3 : -2 * Complex.exp (2 * Real.pi * Complex.I * (s ^ 2 / 2)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  rw [_root_.KZ.pullbackCoeff, deriv_twoCircles]
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((0 - -2 * (Complex.exp
    (2 * Real.pi * Complex.I * (s ^ 2 / 2)) * (2 * Real.pi * Complex.I * s))) /
      (0 - -2 * Complex.exp (2 * Real.pi * Complex.I * (s ^ 2 / 2)))) = s
  rw [zero_sub, zero_sub, neg_div_neg_eq, ← mul_assoc, mul_div_cancel_left₀ _ h3,
    inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]

private theorem integral_pow (u : ℝ) (k : ℕ) :
    ∫ s in (0 : ℝ)..u, (s : ℂ) ^ k = (u : ℂ) ^ (k + 1) / (k + 1) := by
  simp only [← Complex.ofReal_pow]
  rw [intervalIntegral.integral_ofReal, _root_.integral_pow]
  push_cast
  simp

/-- The sum over two factors of the double integrals of the coefficients times the products of the
operators, with the later factor on the left. -/
theorem sum_twoCircles :
    ∑ p, ∑ q, (∫ u in (0 : ℝ)..1, (∫ s in (0 : ℝ)..u, _root_.KZ.pullbackCoeff 3 twoCircles p s) *
      _root_.KZ.pullbackCoeff 3 twoCircles q u) • (twoUnits q * twoUnits p) =
      !![1 / 6, 0; 0, 1 / 3] := by
  have hu : (Finset.univ : Finset {p : Fin 3 × Fin 3 // p.1 < p.2}) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by decide
  have i1 : ∀ u : ℝ, ∫ s in (0 : ℝ)..u, (s : ℂ) = u ^ 2 / 2 := fun u => by
    simpa [one_add_one_eq_two] using integral_pow u 1
  have i2 : ∫ u in (0 : ℝ)..1, (u : ℂ) ^ 2 = 1 / 3 := by
    rw [integral_pow]
    norm_num
  have i3 : ∫ u in (0 : ℝ)..1, (u : ℂ) * u = 1 / 3 := by simpa only [← sq] using i2
  rw [hu]
  simp [twoUnits, pullbackCoeff_twoCircles_fst, pullbackCoeff_twoCircles_snd, Finset.sum_insert,
    i1, i2, i3]
  norm_num

/-- The same sum with the earlier factor on the left. -/
theorem sum_twoCircles_rev :
    ∑ p, ∑ q, (∫ u in (0 : ℝ)..1, (∫ s in (0 : ℝ)..u, _root_.KZ.pullbackCoeff 3 twoCircles p s) *
      _root_.KZ.pullbackCoeff 3 twoCircles q u) • (twoUnits p * twoUnits q) =
      !![1 / 3, 0; 0, 1 / 6] := by
  have hu : (Finset.univ : Finset {p : Fin 3 × Fin 3 // p.1 < p.2}) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by decide
  have i1 : ∀ u : ℝ, ∫ s in (0 : ℝ)..u, (s : ℂ) = u ^ 2 / 2 := fun u => by
    simpa [one_add_one_eq_two] using integral_pow u 1
  have i2 : ∫ u in (0 : ℝ)..1, (u : ℂ) ^ 2 = 1 / 3 := by
    rw [integral_pow]
    norm_num
  have i3 : ∫ u in (0 : ℝ)..1, (u : ℂ) * u = 1 / 3 := by simpa only [← sq] using i2
  rw [hu]
  simp [twoUnits, pullbackCoeff_twoCircles_fst, pullbackCoeff_twoCircles_snd, Finset.sum_insert,
    i1, i2, i3]
  norm_num

end Published2.KZ
