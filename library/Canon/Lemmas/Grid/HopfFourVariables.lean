/-
The variables of the two components of the Hopf link act differently on its minus grid homology.
-/
import Canon.Grid.MinusHomology
import Canon.Lemmas.Grid.BlockedBoundary
import Canon.Lemmas.Grid.HopfFour
import Canon.Lemmas.Grid.MonomialModel
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The two variables of the Hopf link

In the grid diagram `Grid.Diagram.hopfFour` of the Hopf link the columns `0`, `2` lie on one
component and the columns `1`, `3` on the other.  Over the field with two elements the class of
the top state `x₀` in the minus homology is multiplied by the variables of the columns `0` and
`1` into two different classes.

The proof evaluates the coefficient of `x₀` in a chain at the point `U = (0, 1, 0, 1)`.  This
additive function vanishes on boundaries: the rectangles without `X` that end at `x₀` and
contain no `O` of the columns `0`, `2` come in pairs.  It takes the value `1` on
`(U_0 - U_1) x₀`.

* `Grid.Diagram.hopfFour_exists_X_smul_ne`: some class `ξ` has `U_0 ξ ≠ U_1 ξ`.
-/

namespace Grid

namespace Diagram

set_option maxRecDepth 100000 in
/-- For every grid state `y` of size four, the number of rectangles of
`Grid.Diagram.hopfFour` from `y` to the top state that contain no `X` and no `O` of the columns
`0` and `2` is even: the sum over these rectangles of the value at `U = (0, 1, 0, 1)` of the
product of the variables of the `O`s in the rectangle vanishes modulo two. -/
theorem hopfFour_sum_eval_eq_zero (y : Equiv.Perm (Fin 4)) :
    (∑ a : Fin 4, ∑ b : Fin 4,
      if (a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (y a) (y b) (y i)) ∧
          ∀ i, ¬ (InArc a b i ∧ InArc (y a) (y b) (hopfFour.X i))) ∧
          y * Equiv.swap a b = finRotate 4 ^ 2 then
        ∏ i : Fin 4, (![0, 1, 0, 1] i : ZMod 2) ^
          (if InArc a b i ∧ InArc (y a) (y b) (hopfFour.O i) then 1 else 0)
      else 0) = 0 := by
  revert y
  decide +kernel

/-- Over the field with two elements every sign is `1` in the polynomial ring. -/
theorem colSign_mvPolynomial_zmod_two {n : ℕ} (S : EmptyRectB n → ℤˣ) (x : Equiv.Perm (Fin n))
    (a b : Fin n) (hab : a ≠ b) (h : EmptyAt x a b) :
    colSign (MvPolynomial (Fin n) (ZMod 2)) S x a b = 1 := by
  rw [colSign_ofCols (MvPolynomial (Fin n) (ZMod 2)) S x a b hab h]
  rcases Int.units_eq_one_or (S (EmptyRectB.ofCols x a b hab h)) with h' | h'
  · rw [h']
    simp
  · rw [h']
    have h2 : (2 : MvPolynomial (Fin n) (ZMod 2)) = 0 := by
      rw [← map_ofNat (MvPolynomial.C (σ := Fin n) (R := ZMod 2)) 2]
      have h3 : (2 : ZMod 2) = 0 := by decide
      rw [h3, map_zero]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    linear_combination (-1 : MvPolynomial (Fin n) (ZMod 2)) * h2

/-- The coefficient of the top state in a boundary of the associated graded grid complex of
`Grid.Diagram.hopfFour` over the field with two elements vanishes at the point
`U = (0, 1, 0, 1)`. -/
theorem hopfFour_eval_gradedDifferential (S : EmptyRectB 4 → ℤˣ)
    (c : Equiv.Perm (Fin 4) →₀ MvPolynomial (Fin 4) (ZMod 2)) :
    MvPolynomial.eval ![0, 1, 0, 1]
      (hopfFour.gradedDifferential (ZMod 2) S c (finRotate 4 ^ 2)) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, Finsupp.add_apply, map_add, hc, hc', add_zero]
  | single y p =>
    have hp : Finsupp.single y p = p • Finsupp.single y (1 : MvPolynomial (Fin 4) (ZMod 2)) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hp, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
    have key : MvPolynomial.eval ![0, 1, 0, 1]
        (hopfFour.gradedDifferential (ZMod 2) S (Finsupp.single y 1) (finRotate 4 ^ 2)) = 0 := by
      unfold gradedDifferential
      rw [linearCombination_sum_emptyRect_poly_single, Finsupp.finsetSum_apply, map_sum]
      refine Eq.trans ?_ (hopfFour_sum_eval_eq_zero y)
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finsupp.finsetSum_apply, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (y a) (y b) (y i)) ∧
          ∀ i, ¬ (InArc a b i ∧ InArc (y a) (y b) (hopfFour.X i))
      · rw [if_pos h, colSign_mvPolynomial_zmod_two S y a b h.1 h.2.1, one_mul]
        by_cases ht : y * Equiv.swap a b = finRotate 4 ^ 2
        · rw [if_pos ⟨h, ht⟩, ht, Finsupp.single_eq_same, map_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [map_pow, MvPolynomial.eval_X]
        · rw [if_neg fun h' => ht h'.2, Finsupp.single_eq_of_ne (Ne.symm ht), map_zero]
      · rw [if_neg h, if_neg fun h' => h h'.1, Finsupp.zero_apply, map_zero]
    rw [key, mul_zero]

/-- The top state of `Grid.Diagram.hopfFour` is a cycle of the associated graded grid complex:
every rectangle leaving it contains an `X`. -/
theorem hopfFour_gradedDifferential_top (k : Type*) [CommRing k] (S : EmptyRectB 4 → ℤˣ) :
    hopfFour.gradedDifferential k S (Finsupp.single (finRotate 4 ^ 2) 1) = 0 := by
  unfold gradedDifferential
  rw [linearCombination_sum_emptyRect_poly_single]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => if_neg ?_
  rintro ⟨hab, he, hX⟩
  exact hopfFour_not_rectAllowed_top ∅ a b ⟨hab, he, hX, fun i hi => absurd hi (by simp)⟩

/-- **The variables of the two components of the Hopf link act differently.**  Over the field
with two elements and for any signs, the minus homology of `Grid.Diagram.hopfFour` has a class,
that of the top state, whose products with the variables of the columns `0` and `1`, which lie
on different components, are different. -/
theorem hopfFour_exists_X_smul_ne (S : EmptyRectB 4 → ℤˣ) :
    ∃ ξ : hopfFour.minusHomology (ZMod 2) S,
      (MvPolynomial.X 0 : MvPolynomial (Fin 4) (ZMod 2)) • ξ ≠
        (MvPolynomial.X 1 : MvPolynomial (Fin 4) (ZMod 2)) • ξ := by
  unfold minusHomology
  rw [hopfFour.minusDifferential_eq (ZMod 2) S (isSignFunction_of_two_eq_zero (by decide) S)]
  have hz := hopfFour_gradedDifferential_top (ZMod 2) S
  refine ⟨Submodule.Quotient.mk ⟨Finsupp.single (finRotate 4 ^ 2) 1, hz⟩, fun h => ?_⟩
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
    Submodule.mem_comap, LinearMap.mem_range] at h
  obtain ⟨c, hc⟩ := h
  have h1 := hopfFour_eval_gradedDifferential S c
  rw [hc] at h1
  simp at h1

end Diagram

end Grid
