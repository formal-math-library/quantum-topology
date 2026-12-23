import Canon.Lemmas.Teichmuller.Moebius
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# One-parameter groups of Möbius transformations

A matrix of `SL(2, ℝ)` of trace at least two belongs to a one-parameter group.  Its orbits in the
half-plane are regular curves, except at the fixed points.
-/

open UpperHalfPlane Set
open scoped MatrixGroups ContDiff

namespace Teichmuller

/-- The two coefficient functions of the one-parameter groups of matrices of trace `2 c`. -/
theorem exists_flow_coefficients {c : ℝ} (hc : 1 ≤ c) :
    ∃ C S : ℝ → ℝ, ContDiff ℝ ∞ C ∧ ContDiff ℝ ∞ S ∧ C 0 = 1 ∧ S 0 = 0 ∧ C 1 = c ∧ S 1 = 1 ∧
      (∀ t, C t ^ 2 - (c ^ 2 - 1) * S t ^ 2 = 1) ∧
      (∀ t u, C (t + u) = C t * C u + (c ^ 2 - 1) * (S t * S u)) ∧
      (∀ t u, S (t + u) = C t * S u + S t * C u) ∧ HasDerivAt C 0 0 ∧
      ∃ s : ℝ, s ≠ 0 ∧ HasDerivAt S s 0 := by
  obtain rfl | hc := hc.eq_or_lt
  · refine ⟨fun _ => 1, id, contDiff_const, contDiff_id, rfl, rfl, rfl, rfl, by simp, by simp,
      fun t u => by simp [add_comm], hasDerivAt_const 0 1, 1, one_ne_zero, hasDerivAt_id 0⟩
  · set a := Real.arcosh c
    have ha : Real.cosh a = c := Real.cosh_arcosh hc.le
    have ha0 : 0 < a := Real.arcosh_pos hc
    have hs : Real.sinh a ≠ 0 := (Real.sinh_pos_iff.2 ha0).ne'
    have hs2 : c ^ 2 - 1 = Real.sinh a ^ 2 := by rw [← ha, Real.cosh_sq]; ring
    have hlin : HasDerivAt (fun t : ℝ => a * t) a 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
    refine ⟨fun t => Real.cosh (a * t), fun t => Real.sinh (a * t) / Real.sinh a, by fun_prop,
      by fun_prop, by simp, by simp, by simp [ha], by simp [hs], fun t => ?_, fun t u => ?_,
      fun t u => ?_, ?_, a / Real.sinh a, div_ne_zero ha0.ne' hs, ?_⟩
    · rw [hs2, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hs), Real.cosh_sq]
      ring
    · simp only [hs2, mul_add, Real.cosh_add]
      field_simp
    · simp only [mul_add, Real.sinh_add]
      field_simp
      ring
    · simpa using hlin.cosh
    · simpa using hlin.sinh.div_const (Real.sinh a)

/-- A matrix of trace at least two belongs to a one-parameter group, whose orbits in the half-plane
are regular curves, except at the fixed points of the matrix. -/
theorem exists_flow {A : SL(2, ℝ)} (hA : 2 ≤ A 0 0 + A 1 1) :
    ∃ g : ℝ → SL(2, ℝ), Continuous g ∧ g 0 = 1 ∧ g 1 = A ∧ (∀ t u, g (t + u) = g t * g u) ∧
      ∀ z : ℍ, ContDiff ℝ ∞ (fun t => ((g t • z : ℍ) : ℂ)) ∧
        (A • z ≠ z → ∀ t, deriv (fun t => ((g t • z : ℍ) : ℂ)) t ≠ 0) := by
  obtain ⟨c, hc⟩ : ∃ c, A 0 0 + A 1 1 = 2 * c := ⟨(A 0 0 + A 1 1) / 2, by ring⟩
  obtain ⟨C, S, hC, hS, hC0, hS0, hC1, hS1, h1, hCadd, hSadd, hC', s, hs, hS'⟩ :=
    exists_flow_coefficients (c := c) (by linarith)
  have hdet := sl2_det A
  let g (t : ℝ) : SL(2, ℝ) := ⟨!![C t + S t * (A 0 0 - c), S t * A 0 1;
    S t * A 1 0, C t + S t * (A 1 1 - c)], by
      rw [Matrix.det_fin_two_of]
      linear_combination h1 t + S t ^ 2 * hdet + (C t * S t - S t ^ 2 * c) * hc⟩
  have hg (t : ℝ) : (g t : Matrix (Fin 2) (Fin 2) ℝ) = !![C t + S t * (A 0 0 - c), S t * A 0 1;
    S t * A 1 0, C t + S t * (A 1 1 - c)] := rfl
  have hsm (i j : Fin 2) : ContDiff ℝ ∞ fun t => g t i j := by
    fin_cases i <;> fin_cases j <;> simp [hg] <;> fun_prop
  have hg0 : g 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hg, hC0, hS0]
  have hadd (t u : ℝ) : g (t + u) = g t * g u := by
    have h2 := hCadd t u
    have h3 := hSadd t u
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, hg, hg, hg, h2, h3]
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination S t * S u * hdet - S t * S u * A 0 0 * hc
    · linear_combination -(S t * S u * A 0 1) * hc
    · linear_combination -(S t * S u * A 1 0) * hc
    · linear_combination S t * S u * hdet - S t * S u * A 1 1 * hc
  refine ⟨g, continuous_sl2 g fun i j => (hsm i j).continuous, hg0, ?_, hadd, fun z =>
    ⟨contDiff_sl2_smul g hsm z, fun hz => ?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hg, hC1, hS1]
  · have h00 : HasDerivAt (fun t => g t 0 0) (0 + s * (A 0 0 - c)) 0 := hC'.add (hS'.mul_const _)
    have h01 : HasDerivAt (fun t => g t 0 1) (s * A 0 1) 0 := hS'.mul_const _
    have h10 : HasDerivAt (fun t => g t 1 0) (s * A 1 0) 0 := hS'.mul_const _
    have h11 : HasDerivAt (fun t => g t 1 1) (0 + s * (A 1 1 - c)) 0 := hC'.add (hS'.mul_const _)
    refine deriv_flow_ne_zero g hg0 hadd z _
      (hasDerivAt_sl2_path_zero g hg0 _ _ _ _ h00 h01 h10 h11 z) fun hv => hz ?_
    apply UpperHalfPlane.ext
    rw [sl2_smul_coe, div_eq_iff (sl2_denom_ne_zero A z)]
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
    refine mul_left_cancel₀ hs' ?_
    push_cast at hv
    linear_combination hv

end Teichmuller
