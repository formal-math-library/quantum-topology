/-
The crossings with the protected loops through Fox derivatives.
-/
import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Lemmas.StableMappingClass.Boundaries.Cut

/-!
# Crossings with a loop through Fox derivatives

For a surface with free fundamental group on `a 0, b 0, …, a (g - 1), b (g - 1)`, the element
`StableMappingClass.Boundaries.cut i u` of the group ring counts the crossings of the chord from `1`
to `u` with the translates of the loop `a i`.  It obeys the product rule of the official Fox
derivatives, hence is a combination of them, with coefficients that are written down here.

## Main result

* `Published2.Links.FoxCalculus.cut_eq_sum_foxDerivativeB`: the formula.
-/

namespace Published2.Links.FoxCalculus

open StableMappingClass StableMappingClass.FreeModel StableMappingClass.Boundaries Surface.Johnson
  MonoidAlgebra

/-- A map from a free group to its integral group ring with the product rule of the Fox derivatives
is the combination of the official Fox derivatives with its values on the generators. -/
theorem eq_sum_foxDerivativeB_mul {α : Type*} [Fintype α] [DecidableEq α]
    {D : FreeGroup α → MonoidAlgebra ℤ (FreeGroup α)}
    (hD : ∀ u v, D (u * v) = D u + of ℤ _ u * D v) (u : FreeGroup α) :
    D u = ∑ x, FreeGroup.foxDerivativeB x (of ℤ _ u) * D (FreeGroup.of x) := by
  have h₁ : D 1 = 0 := by simpa [← one_def] using hD 1 1
  have hinv (u : FreeGroup α) : D u⁻¹ = -(of ℤ _ u⁻¹ * D u) := by
    have h := hD u⁻¹ u
    rw [inv_mul_cancel, h₁] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  induction u using FreeGroup.induction_on with
  | C1 => simp only [h₁, map_one, FreeGroup.foxDerivative_one, zero_mul, Finset.sum_const_zero]
  | of a => simp only [FreeGroup.foxDerivative_of_of, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  | inv_of a h =>
    rw [hinv, h]
    simp only [FreeGroup.foxDerivative_of_inv, neg_mul, mul_assoc, Finset.sum_neg_distrib,
      Finset.mul_sum]
  | mul u v hu hv =>
    rw [hD, hu, hv]
    simp only [FreeGroup.foxDerivative_of_mul, add_mul, mul_assoc, Finset.sum_add_distrib,
      Finset.mul_sum]

variable {g : ℕ}

/-- The crossings of a generator of a later handle. -/
theorem cut_of_later (i : Fin g) {x : Fin g ⊕ Fin g} (hx : i < Sum.elim id id x) :
    cut i (FreeGroup.of x) = (1 - of ℤ _ (FreeGroup.of x)) * (1 - of ℤ _ (genA i)⁻¹) := by
  have h : 4 * (i : ℕ) + 2 < letterRank (x, true) ∧ 4 * (i : ℕ) + 2 < letterRank (x, false) := by
    rcases x with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr, id, Fin.lt_def] at hx <;>
      simp only [letterRank] <;> omega
  rw [cut_of_ne i (by rintro rfl; exact hx.false), if_pos (by omega), if_pos h.1.le,
    if_pos (by omega), if_pos h.2]
  simp only [of_apply, sub_mul, mul_sub, one_mul, mul_one, single_mul_single]
  abel

/-- The crossings with the translates of the loop `a i` are the following combination of the
official Fox derivatives: the derivative by `a i` times `1 - a i`, the derivative by `b i` times
`1 - (a i)⁻¹ - b i`, and for every generator `x` of a later handle the derivative by `x` times
`(1 - x) (1 - (a i)⁻¹)`. -/
theorem cut_eq_sum_foxDerivativeB (i : Fin g) (u : FreeGroup (Fin g ⊕ Fin g)) :
    cut i u =
      FreeGroup.foxDerivativeB (Sum.inl i) (of ℤ _ u) * (1 - of ℤ _ (genA i)) +
      FreeGroup.foxDerivativeB (Sum.inr i) (of ℤ _ u) *
        (1 - of ℤ _ (genA i)⁻¹ - of ℤ _ (genB i)) +
      ∑ x with i < Sum.elim id id x, FreeGroup.foxDerivativeB x (of ℤ _ u) *
        ((1 - of ℤ _ (FreeGroup.of x)) * (1 - of ℤ _ (genA i)⁻¹)) := by
  have h : ({Sum.inl i, Sum.inr i} : Finset (Fin g ⊕ Fin g)) ⊆
      Finset.univ.filter fun x ↦ ¬ i < Sum.elim id id x := by
    simp [Finset.insert_subset_iff]
  rw [eq_sum_foxDerivativeB_mul (cut_mul i) u,
    ← Finset.sum_filter_not_add_sum_filter _ fun x ↦ i < Sum.elim id id x,
    ← Finset.sum_subset h, Finset.sum_pair (by simp)]
  · congr 1
    · exact congrArg₂ (_ * · + _ * ·) (cut_genA_self i) (cut_genB_self i)
    · exact Finset.sum_congr rfl fun x hx ↦
        congrArg (_ * ·) (cut_of_later i (Finset.mem_filter.1 hx).2)
  · rintro (j | j) hj hj'
    all_goals
      have hj : j < i := lt_of_le_of_ne (by simpa using hj) (by rintro rfl; simp at hj')
    · exact (congrArg (_ * ·) (cut_of_lt hj).1).trans (mul_zero _)
    · exact (congrArg (_ * ·) (cut_of_lt hj).2).trans (mul_zero _)

end Published2.Links.FoxCalculus
