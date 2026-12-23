/-
Trigonometric polynomials with given values and derivatives at three points of the circle.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Trigonometric fields

The products of three linear functions of `cos x` and `sin x`, with coefficients in a vector space,
are a family of periodic functions with finitely many parameters.  At two points of the circle their
derivatives, and at a third point their values, can be prescribed freely.

## Main definition

* `KnotContact.trigField c`: the periodic function with the coefficients `c`.

## Main results

* `KnotContact.contDiff_trigField`: it is smooth in the coefficients and the variable.
* `KnotContact.exists_trigField_jet`: given values and derivatives.
-/

open scoped ContDiff
open Real

noncomputable section

namespace KnotContact

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The periodic function `∑ σ, e (σ 0) e (σ 1) e (σ 2) c σ`, where `e` is `1, cos, sin`. -/
def trigField (c : (Fin 3 → Fin 3) → V) (x : ℝ) : V :=
  ∑ σ, (∏ i, ![1, cos x, sin x] (σ i)) • c σ

theorem trigField_add (c c' : (Fin 3 → Fin 3) → V) (x : ℝ) :
    trigField (c + c') x = trigField c x + trigField c' x := by
  simp [trigField, smul_add, Finset.sum_add_distrib]

theorem trigField_smul (ε : ℝ) (c : (Fin 3 → Fin 3) → V) (x : ℝ) :
    trigField (ε • c) x = ε • trigField c x := by
  simp [trigField, Finset.smul_sum, smul_comm ε]

theorem periodic_trigField (c : (Fin 3 → Fin 3) → V) :
    Function.Periodic (trigField c) (2 * π) := fun x => by
  simp [trigField, cos_add_two_pi, sin_add_two_pi]

theorem contDiff_trigField :
    ContDiff ℝ ∞ fun p : ((Fin 3 → Fin 3) → V) × ℝ => trigField p.1 p.2 := by
  refine ContDiff.sum fun σ _ => ContDiff.smul (contDiff_prod fun i _ => ?_) ?_
  · generalize σ i = k
    fin_cases k <;> simp <;> fun_prop
  · fun_prop

/-- Products of three linear functions of `cos` and `sin`, times a vector, are in the family. -/
theorem exists_trigField_eq (α : Fin 3 → Fin 3 → ℝ) (u : V) :
    ∃ c, ∀ x, trigField c x = (∏ i, ∑ k, α i k * ![1, cos x, sin x] k) • u := by
  refine ⟨fun σ => (∏ i, α i (σ i)) • u, fun x => ?_⟩
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_smul, ← Finset.prod_mul_distrib]
  simp only [mul_comm]

theorem contDiff_trigField_right (c : (Fin 3 → Fin 3) → V) : ContDiff ℝ ∞ (trigField c) := by
  have h := (contDiff_trigField (V := V)).comp (contDiff_prodMk_right c)
  exact h

theorem differentiable_trigField (c : (Fin 3 → Fin 3) → V) : Differentiable ℝ (trigField c) :=
  (contDiff_trigField_right c).differentiable (by simp)

/-- A field that vanishes at three points and, with its derivative, at the second of them. -/
theorem exists_trigField_deriv {s t r : ℝ} (hst : cos (s - t) ≠ 1) (hsr : cos (s - r) ≠ 1) (u : V) :
    ∃ c, trigField c s = 0 ∧ trigField c t = 0 ∧ trigField c r = 0 ∧ deriv (trigField c) s = u ∧
      deriv (trigField c) t = 0 := by
  have ha : (1 - cos (s - t)) * (1 - cos (s - r)) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 hst.symm) (sub_ne_zero.2 hsr.symm)
  obtain ⟨c, hc⟩ := exists_trigField_eq ![![0, -sin s, cos s], ![1, -cos t, -sin t],
    ![1, -cos r, -sin r]] (((1 - cos (s - t)) * (1 - cos (s - r)))⁻¹ • u)
  have hf : trigField c = fun x => (sin (x - s) * (1 - cos (x - t)) * (1 - cos (x - r))) •
      ((1 - cos (s - t)) * (1 - cos (s - r)))⁻¹ • u := by
    funext x
    rw [hc]
    congr 1
    simp [Fin.prod_univ_three, Fin.sum_univ_three, sin_sub, cos_sub]
    ring
  have hd (x : ℝ) : deriv (trigField c) x = (cos (x - s) * (1 - cos (x - t)) * (1 - cos (x - r)) +
      sin (x - s) * sin (x - t) * (1 - cos (x - r)) +
      sin (x - s) * (1 - cos (x - t)) * sin (x - r)) •
      ((1 - cos (s - t)) * (1 - cos (s - r)))⁻¹ • u := by
    rw [hf]
    refine (HasDerivAt.smul_const ((((hasDerivAt_id x).sub_const s).sin.fun_mul
      (((hasDerivAt_id x).sub_const t).cos.const_sub 1)).fun_mul
      (((hasDerivAt_id x).sub_const r).cos.const_sub 1)) _).deriv.trans ?_
    congr 1
    simp
    ring
  refine ⟨c, by simp [hf], by simp [hf], by simp [hf], ?_, ?_⟩
  · rw [hd]
    simp [smul_inv_smul₀ ha, -mul_inv_rev]
  · rw [hd]
    simp

/-- **Trigonometric fields with given values and derivatives.** -/
theorem exists_trigField_jet {s t r : ℝ} (hst : cos (s - t) ≠ 1) (hsr : cos (s - r) ≠ 1)
    (htr : cos (t - r) ≠ 1) (v u₁ u₂ : V) :
    ∃ c, trigField c s = 0 ∧ trigField c t = 0 ∧ trigField c r = v ∧ deriv (trigField c) s = u₁ ∧
      deriv (trigField c) t = u₂ := by
  obtain ⟨c₁, h1s, h1t, h1r, h1s', h1t'⟩ := exists_trigField_deriv hst hsr u₁
  obtain ⟨c₂, h2t, h2s, h2r, h2t', h2s'⟩ := exists_trigField_deriv
    (by rwa [← cos_neg, neg_sub] : cos (t - s) ≠ 1) htr u₂
  have ha : (1 - cos (r - s)) * (1 - cos (r - t)) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (by rwa [← cos_neg, neg_sub, ne_comm]))
      (sub_ne_zero.2 (by rwa [← cos_neg, neg_sub, ne_comm]))
  obtain ⟨c, hc⟩ := exists_trigField_eq ![![1, -cos s, -sin s], ![1, -cos t, -sin t],
    ![1, 0, 0]] (((1 - cos (r - s)) * (1 - cos (r - t)))⁻¹ • v)
  have hf : trigField c = fun x => ((1 - cos (x - s)) * (1 - cos (x - t))) •
      ((1 - cos (r - s)) * (1 - cos (r - t)))⁻¹ • v := by
    funext x
    rw [hc]
    congr 1
    simp [Fin.prod_univ_three, Fin.sum_univ_three, cos_sub]
    ring
  have hd (x : ℝ) : deriv (trigField c) x = (sin (x - s) * (1 - cos (x - t)) +
      (1 - cos (x - s)) * sin (x - t)) • ((1 - cos (r - s)) * (1 - cos (r - t)))⁻¹ • v := by
    rw [hf]
    refine (HasDerivAt.smul_const ((((hasDerivAt_id x).sub_const s).cos.const_sub 1).fun_mul
      (((hasDerivAt_id x).sub_const t).cos.const_sub 1)) _).deriv.trans ?_
    simp
  have hadd : trigField (c + c₁ + c₂) = fun x => trigField c x + trigField c₁ x + trigField c₂ x :=
    funext fun x => by rw [trigField_add, trigField_add]
  have hd' (x : ℝ) : deriv (trigField (c + c₁ + c₂)) x =
      deriv (trigField c) x + deriv (trigField c₁) x + deriv (trigField c₂) x := by
    rw [hadd]
    exact (((differentiable_trigField c x).hasDerivAt.fun_add
      (differentiable_trigField c₁ x).hasDerivAt).fun_add
        (differentiable_trigField c₂ x).hasDerivAt).deriv
  refine ⟨c + c₁ + c₂, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hadd, h1s, h2s, hf]
  · simp [hadd, h1t, h2t, hf]
  · simp [hadd, h1r, h2r, hf, smul_inv_smul₀ ha, -mul_inv_rev]
  · simp [hd', h1s', h2s', hd]
  · simp [hd', h1t', h2t', hd]

end KnotContact
