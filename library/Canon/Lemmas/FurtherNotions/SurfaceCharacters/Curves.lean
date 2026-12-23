/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.UnitaryChart
import Canon.Lemmas.FurtherNotions.SurfaceCharacters.Parity

/-!
# Entire curves of matrices

Two matrices of `SL₂(ℂ)` are joined by a curve of such matrices, defined on the complex line,
whose entries are entire functions.  Finitely many entire functions, none of them identically
zero, have a common point at which none of them vanishes.  Together these make polynomials on
families of matrices of determinant one behave as on an irreducible variety.

## Main results

* `FurtherNotions.SurfaceCharacters.exists_curve`: the curves.
* `FurtherNotions.SurfaceCharacters.exists_mul_ne_zero`: the common point, for two functions.
* `FurtherNotions.SurfaceCharacters.differentiable_eval_coordinates`: a polynomial in the entries is an
  entire function along an entire curve.
-/

open Matrix CharacterVariety

namespace FurtherNotions.SurfaceCharacters

/-- Two entire functions, neither of them identically zero, have a product which is not
identically zero. -/
theorem exists_mul_ne_zero {φ ψ : ℂ → ℂ} (hφ : Differentiable ℂ φ) (hψ : Differentiable ℂ ψ)
    (h1 : ∃ z, φ z ≠ 0) (h2 : ∃ z, ψ z ≠ 0) : ∃ z, φ z * ψ z ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨z, hz⟩ := h1
  obtain ⟨w, hw⟩ := h2
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero
    (Complex.analyticOnNhd_univ_iff_differentiable.2 hφ)
    (Complex.analyticOnNhd_univ_iff_differentiable.2 hψ) (fun x _ => hcon x) isPreconnected_univ
    with h | h
  · exact hz (h z trivial)
  · exact hw (h w trivial)

/-- Every matrix of `SL₂` is a product of four elementary matrices. -/
theorem exists_eq_elementary (g : SpecialLinearGroup (Fin 2) ℂ) :
    ∃ c : Fin 4 → ℂ, g.1 = !![1, c 0; 0, 1] * !![1, 0; c 1, 1] * !![1, c 2; 0, 1] *
      !![1, 0; c 3, 1] := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← det_fin_two]
    exact g.2
  obtain ⟨x, hx⟩ : ∃ x : ℂ, g.1 1 0 - g.1 1 1 * x ≠ 0 := by
    by_cases h : g.1 1 0 = 0
    · have h1 : g.1 1 1 ≠ 0 := fun h1 => by simp [h, h1] at hdet
      exact ⟨-(g.1 1 1)⁻¹, by rw [h, mul_neg, mul_inv_cancel₀ h1]; norm_num⟩
    · exact ⟨0, by simpa using h⟩
  obtain ⟨v, hv⟩ : ∃ v, v = g.1 1 0 - g.1 1 1 * x := ⟨_, rfl⟩
  rw [← hv] at hx
  have hr : g.1 1 0 = v + g.1 1 1 * x := by rw [hv]; ring
  rw [hr] at hdet
  refine ⟨![(g.1 0 0 - 1 - g.1 0 1 * x) / v, v, (g.1 1 1 - 1) / v, x], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, Fin.zero_eta, Fin.mk_one, cons_val, mul_one, mul_zero, zero_mul, one_mul,
      add_zero, zero_add] <;> field_simp
  · linear_combination (-x) * hdet
  · linear_combination -hdet
  · linear_combination hr
  · ring

/-- **Curves in `SL₂(ℂ)`.**  Two matrices of `SL₂(ℂ)` are joined by an entire curve of matrices
of `SL₂(ℂ)`. -/
theorem exists_curve (g h : SpecialLinearGroup (Fin 2) ℂ) :
    ∃ M : ℂ → SpecialLinearGroup (Fin 2) ℂ, IsHolomorphicMatrix (fun z => (M z).1) ∧
      M 0 = g ∧ M 1 = h := by
  obtain ⟨c, hc⟩ := exists_eq_elementary g
  obtain ⟨d, hd⟩ := exists_eq_elementary h
  let e : ℂ → Fin 4 → ℂ := fun z i => c i + z * (d i - c i)
  have he : ∀ i, Differentiable ℂ fun z => e z i := fun i => by
    fun_prop
  let M : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z => !![1, e z 0; 0, 1] * !![1, 0; e z 1, 1] *
    !![1, e z 2; 0, 1] * !![1, 0; e z 3, 1]
  have hM : ∀ z, (M z).det = 1 := fun z => by
    simp only [M, det_mul]
    simp [det_fin_two]
  have hU : ∀ i, IsHolomorphicMatrix fun z => (!![1, e z i; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) :=
    fun i k l => by
      fin_cases k <;> fin_cases l <;> simp [he i]
  have hL : ∀ i, IsHolomorphicMatrix fun z => (!![1, 0; e z i, 1] : Matrix (Fin 2) (Fin 2) ℂ) :=
    fun i k l => by
      fin_cases k <;> fin_cases l <;> simp [he i]
  refine ⟨fun z => ⟨M z, hM z⟩, (((hU 0).mul (hL 1)).mul (hU 2)).mul (hL 3),
    Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [hc]
    simp [M, e]
  · rw [hd]
    simp [M, e]

variable {α : Type*}

/-- A polynomial in the entries of a family of matrices is an entire function along an entire
curve of families. -/
theorem differentiable_eval_coordinates {Y : ℂ → α → Matrix (Fin 2) (Fin 2) ℂ}
    (hY : ∀ a, IsHolomorphicMatrix fun z => Y z a) (p : MvPolynomial (α × Fin 2 × Fin 2) ℂ) :
    Differentiable ℂ fun z => MvPolynomial.eval (coordinates (Y z)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.fun_add hq
  | mul_X p q hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.fun_mul (hY q.1 q.2.1 q.2.2)

end FurtherNotions.SurfaceCharacters
