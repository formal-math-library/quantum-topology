/-
Two orientations of a connected family of Fredholm operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Coincidence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Comparable

/-!
# Orientations of connected families

The signs of two orientations of a continuous family of Fredholm operators differ by a factor which
does not jump.  So it is the same for all parameters of a connected space.

## Main result

* `FurtherProofs.InstantonKnot.Orientation.isMultiple_of_preconnectedSpace`: **orientations are
  unique** up to one sign.
-/

open ContinuousLinearMap (IsFredholm)

namespace FurtherProofs.InstantonKnot

/-- **Two orientations** of a connected family of Fredholm operators differ by one sign. -/
theorem Orientation.isMultiple_of_preconnectedSpace {E F Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace Z] [PreconnectedSpace Z] {D : Z → E →L[ℝ] F} (hD : Continuous D)
    (hF : ∀ z, IsFredholm (D z)) {o o' : Orientation D} {e : ℤˣ} {z₀ : Z}
    (h : ∀ ⦃p q : ℕ⦄ ⦃S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)⦄, corner S = D z₀ →
      S.IsInvertible → o'.sign z₀ S = e * o.sign z₀ S) : o.IsMultiple e o' := by
  have h0 := isMoving_comparable hD hF
  obtain ⟨σ, hσ, h1⟩ := h0.exists_orientsMoving_eq (fun z => self_mem_comparable (D z)) o
  obtain ⟨τ, hτ, h2⟩ := h0.exists_orientsMoving_eq (fun z => self_mem_comparable (D z)) o'
  obtain ⟨c, -, hc⟩ := (hσ.orients z₀).exists_isMultiple (hτ.orients z₀) (h0.isOperatorClass z₀)
  obtain ⟨p₀, q₀, S₀, hS₀, i₀⟩ := exists_corner_eq (hF z₀)
  have h3 := hc S₀ (hS₀ ▸ self_mem_comparable _) i₀
  have h4 := o.sign_mul_self hS₀ i₀
  rw [h1 hS₀ i₀, h2 hS₀ i₀, h hS₀ i₀] at h3
  obtain rfl : (e : ℤ) = c := by linear_combination o.sign z₀ S₀ * h3 - (e - c) * h4
  intro z p q S hS hi
  rw [← h1 hS hi, ← h2 hS hi]
  exact hσ.isMultiple hτ hc z S (hS ▸ self_mem_comparable _) hi

end FurtherProofs.InstantonKnot
