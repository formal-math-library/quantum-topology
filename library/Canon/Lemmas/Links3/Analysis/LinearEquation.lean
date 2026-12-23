/-
Linear differential equations on a compact interval.
-/
import Canon.Lemmas.Analysis.LinearEquationLine
import Mathlib.Algebra.Star.Unitary
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Linear differential equations on a compact interval

A linear differential equation whose coefficient is continuous between the times `0` and `τ` has at
most one solution with a given value at `0`.  In a complete normed algebra the equation `x' = ω x`
has a solution that begins with `1`.

## Main results

* `Published3.LinearEquation.eqOn`: uniqueness.
* `Published3.LinearEquation.exists_solution`: existence.
* `Published3.LinearEquation.mem_unitary`: the solution is unitary if the coefficient is
  skew-adjoint.
-/

open Set

namespace Published3.LinearEquation

/-- Two solutions of a linear differential equation with continuous coefficient that agree at `0`
agree on the whole interval. -/
theorem eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {τ : ℝ} {L : ℝ → E →L[ℝ] E}
    (hL : ContinuousOn L (uIcc 0 τ)) {f g : ℝ → E}
    (hf : ∀ t ∈ uIcc 0 τ, HasDerivWithinAt f (L t (f t)) (uIcc 0 τ) t)
    (hg : ∀ t ∈ uIcc 0 τ, HasDerivWithinAt g (L t (g t)) (uIcc 0 τ) t) (h : f 0 = g 0) :
    EqOn f g (uIcc 0 τ) := by
  obtain ⟨K, hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn hL
  have hLip : ∀ t ∈ uIcc 0 τ, LipschitzOnWith K.toNNReal (fun x => L t x) univ := fun t ht =>
    ((L t).lipschitz.weaken (NNReal.coe_le_coe.1
      ((hK t ht).trans (Real.le_coe_toNNReal K)))).lipschitzOnWith
  have hcf : ContinuousOn f (uIcc 0 τ) := fun t ht => (hf t ht).continuousWithinAt
  have hcg : ContinuousOn g (uIcc 0 τ) := fun t ht => (hg t ht).continuousWithinAt
  rcases le_total 0 τ with hτ | hτ
  · rw [uIcc_of_le hτ] at *
    exact ODE_solution_unique_of_mem_Icc_right
      (fun t ht => hLip t (Ico_subset_Icc_self ht)) hcf
      (fun t ht => (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)) (fun _ _ => mem_univ _) hcg
      (fun t ht => (hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)) (fun _ _ => mem_univ _) h
  · rw [uIcc_of_ge hτ] at *
    exact ODE_solution_unique_of_mem_Icc_left
      (fun t ht => hLip t (Ioc_subset_Icc_self ht)) hcf
      (fun t ht => (hf t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ht)) (fun _ _ => mem_univ _) hcg
      (fun t ht => (hg t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ht)) (fun _ _ => mem_univ _) h

/-- In a complete normed algebra the equation `x' = ω x` with continuous coefficient has a solution
that begins with `1`. -/
theorem exists_solution {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {τ : ℝ}
    {ω : ℝ → A} (hω : ContinuousOn ω (uIcc 0 τ)) :
    ∃ G : ℝ → A, G 0 = 1 ∧ ∀ t ∈ uIcc 0 τ, HasDerivWithinAt G (ω t * G t) (uIcc 0 τ) t := by
  obtain ⟨G, h0, hG⟩ := LinearEquationLine.exists_solution (hω.comp_continuous
    (continuous_subtype_val.comp (continuous_projIcc (h := min_le_max))) fun t => Subtype.prop _)
  refine ⟨G, h0, fun t ht => ?_⟩
  have h := (hG t).hasDerivWithinAt (s := uIcc 0 τ)
  rwa [Function.comp_apply, Function.comp_apply, projIcc_of_mem _ ht] at h

/-- A solution of `x' = ω x` that begins with `1` is unitary if the coefficient is skew-adjoint. -/
theorem mem_unitary {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] [ContinuousStar A]
    [StarModule ℝ A] {τ : ℝ} {ω G : ℝ → A} (hω : ContinuousOn ω (uIcc 0 τ))
    (hs : ∀ t ∈ uIcc 0 τ, star (ω t) = -ω t) (h0 : G 0 = 1)
    (hG : ∀ t ∈ uIcc 0 τ, HasDerivWithinAt G (ω t * G t) (uIcc 0 τ) t) {t : ℝ}
    (ht : t ∈ uIcc 0 τ) : G t ∈ unitary A := by
  have hG' : ∀ t ∈ uIcc 0 τ, HasDerivWithinAt (fun t => star (G t)) (-(star (G t) * ω t))
      (uIcc 0 τ) t := fun t ht =>
    (hG t ht).star.congr_deriv (by rw [star_mul, hs t ht, mul_neg])
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩
  · refine eqOn (L := fun _ => 0) (f := fun t => star (G t) * G t) (g := fun _ => 1)
      continuousOn_const (fun s hs => ?_) (fun s _ => ?_) (by simp [h0]) ht
    · exact ((hG' s hs).mul (hG s hs)).congr_deriv (by simp [mul_assoc])
    · simpa using hasDerivWithinAt_const s (uIcc 0 τ) (1 : A)
  · refine eqOn (L := fun t => ContinuousLinearMap.mul ℝ A (ω t) -
      (ContinuousLinearMap.mul ℝ A).flip (ω t)) (f := fun t => G t * star (G t)) (g := fun _ => 1)
      (((ContinuousLinearMap.mul ℝ A).continuous.comp_continuousOn hω).sub
        ((ContinuousLinearMap.mul ℝ A).flip.continuous.comp_continuousOn hω))
      (fun s hs => ?_) (fun s _ => ?_) (by simp [h0]) ht
    · exact ((hG s hs).mul (hG' s hs)).congr_deriv (by simp [mul_assoc, sub_eq_add_neg])
    · simpa using hasDerivWithinAt_const s (uIcc 0 τ) (1 : A)

end Published3.LinearEquation
