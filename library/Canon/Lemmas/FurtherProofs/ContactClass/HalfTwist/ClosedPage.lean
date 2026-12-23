/-
The closed pages of a complex function and of its angle.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.PageMap
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.PageScrew

/-!
# Closed pages

A closed page of a complex function is the set of its zeros with a page of its angle.

## Main results

* `HalfTwist.closedPage_eq_pageFunction`: the closed page of a function, by its angle.
* `HalfTwist.IsBookFunction.closedPage_eq`: the closed page of the function of an open book.
-/

open Set
open scoped Manifold

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

section Function

variable {M : Type*}

/-- A point is in the closed page if the turned function is a negative number or zero there. -/
theorem mem_closedPage_iff {θ : ℝ} {F : M → ℂ} {x : M} :
    x ∈ closedPage θ F ↔ pageFunction θ F x = ((-‖F x‖ : ℝ) : ℂ) := by
  have h4 : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  constructor
  · rintro ⟨r, hr, h⟩
    have h1 : ‖F x‖ = r := by
      rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr]
    rw [pageFunction, h1, h]
    push_cast
    linear_combination -(r : ℂ) * h4
  · intro h
    refine ⟨‖F x‖, norm_nonneg _, ?_⟩
    rw [pageFunction] at h
    push_cast at h
    linear_combination -(F x) * h4 - Complex.exp (θ * Complex.I) * h

/-- The closed page is the set of zeros and the page of the unit function. -/
theorem closedPage_eq_pageFunction (θ : ℝ) (F : M → ℂ) :
    closedPage θ F =
      {x | F x = 0} ∪ {x | pageFunction θ (fun x => F x / (‖F x‖ : ℂ)) x = -1} := by
  ext x
  rw [mem_closedPage_iff]
  by_cases h0 : F x = 0
  · simp [h0, pageFunction]
  · have h1 : (‖F x‖ : ℂ) ≠ 0 := by simpa using h0
    have h2 : pageFunction θ (fun x => F x / (‖F x‖ : ℂ)) x = pageFunction θ F x / ‖F x‖ := by
      simp only [pageFunction]
      ring
    simp only [mem_union, mem_ofPred_eq, h0, false_or, h2, div_eq_iff h1]
    push_cast
    rw [neg_one_mul]

end Function

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {ρ s : M → ℂ} {θ : ℝ}

/-- The turned book function off the binding. -/
theorem IsBookFunction.pageFunction_eq
    (hs : IsBookFunction L (fun x => -(Complex.exp (θ * Complex.I) * ρ x)) s) {x : M}
    (hx : x ∉ ⋃ i, range (L i)) : pageFunction θ s x = ‖s x‖ * ρ x := by
  have h4 : Complex.exp (-(θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [pageFunction]
  nth_rw 1 [hs.eq_mul _ hx]
  linear_combination ‖s x‖ * ρ x * h4

/-- The closed page of a book function. -/
theorem IsBookFunction.closedPage_eq
    (hs : IsBookFunction L (fun x => -(Complex.exp (θ * Complex.I) * ρ x)) s) :
    closedPage θ s = (⋃ i, range (L i)) ∪ {x | ρ x = -1} := by
  ext x
  rw [mem_closedPage_iff]
  by_cases hx : x ∈ ⋃ i, range (L i)
  · simp [(hs.eq_zero_iff x).2 hx, pageFunction, hx]
  · have h1 : (‖s x‖ : ℂ) ≠ 0 := by simpa using mt (hs.eq_zero_iff x).1 hx
    rw [hs.pageFunction_eq hx, Complex.ofReal_neg, ← mul_neg_one, mul_right_inj' h1]
    simp [hx]

end FurtherProofs.ContactClass.HalfTwist
