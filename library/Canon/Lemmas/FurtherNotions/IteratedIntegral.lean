/-
Integrals of forms in several points.
-/
import Canon.Analysis.Complex.TopologicalRecursion.LogCurve

/-!
# Integrals of forms in several points

## Main definitions

* `FurtherNotions.IsIterated`: the integrals over several paths, one after the other.

## Main results

* `FurtherNotions.IsIterated.eq_sum`: the integrals of a sum of products of one-forms.
-/

noncomputable section

open Set TopologicalRecursion
open scoped Manifold

namespace FurtherNotions

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The numbers `I n γ f` are the integrals of the forms `f` in `n` points, the first over the path
`γ 0`, the second over `γ 1`, … -/
def IsIterated (I : (n : ℕ) → (Fin n → ℝ → X) → ((Fin n → X) → ℂ) → ℂ) : Prop :=
  (∀ γ f, I 0 γ f = f Fin.elim0) ∧ ∀ n γ f, I (n + 1) γ f =
    integralAlong (fun p => I n (Fin.tail γ) fun q => f (Fin.cons p q)) (γ 0)

/-- The integrals of a sum of products of one-forms. -/
theorem IsIterated.eq_sum {I : (n : ℕ) → (Fin n → ℝ → X) → ((Fin n → X) → ℂ) → ℂ}
    (hI : IsIterated I) {A : Type*} [Fintype A] {φ : A → X → ℂ} {n : ℕ} {γ : Fin n → ℝ → X}
    (hφ : ∀ a i, IntervalIntegrable (fun t => φ a (γ i t) * velocity (γ i) t)
      MeasureTheory.volume 0 1) {k : A → ℂ} {f : (Fin n → X) → ℂ}
    (hf : ∀ q : Fin n → X, (∀ i, ∃ t ∈ Icc (0 : ℝ) 1, q i = γ i t) →
      f q = ∑ a, k a * ∏ i, φ a (q i)) :
    I n γ f = ∑ a, k a * ∏ i, integralAlong (φ a) (γ i) := by
  induction n generalizing k with
  | zero => simpa [hI.1] using hf Fin.elim0 fun i => i.elim0
  | succ n ih =>
    have h1 : ∀ t ∈ uIcc (0 : ℝ) 1, I n (Fin.tail γ)
        (fun q => f (Fin.cons (γ 0 t) q)) * velocity (γ 0) t =
          ∑ a, (k a * ∏ i, integralAlong (φ a) (γ (Fin.succ i))) *
            (φ a (γ 0 t) * velocity (γ 0) t) := fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      rw [ih (γ := Fin.tail γ) (k := fun a => k a * φ a (γ 0 t)) (fun a i => hφ a i.succ)
        fun q hq => ?_, Finset.sum_mul]
      · refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Fin.tail]
        ring
      · rw [hf]
        · simp [Fin.prod_univ_succ, mul_assoc]
        · refine Fin.cases ⟨t, ht, rfl⟩ fun i => ?_
          exact hq i
    rw [hI.2]
    refine (intervalIntegral.integral_congr h1).trans ?_
    rw [intervalIntegral.integral_finsetSum fun a _ => (hφ a 0).const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [intervalIntegral.integral_const_mul, Fin.prod_univ_succ, mul_assoc,
      mul_comm (∏ i, integralAlong (φ a) (γ (Fin.succ i)))]
    rfl

end FurtherNotions

end
