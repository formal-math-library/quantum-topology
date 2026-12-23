import Canon.Lemmas.LMOV.Assembly.Criterion
import Canon.Published2.GenusExpansion

/-!
# Genus expansions with coefficients in a ring

The criterion for a finite genus expansion speaks of the sums of terms `c z ^ (2g) a ^ j` whose
numbers `c` lie in a subring of the rational numbers.  They are `z²` times the official genus
expansions, which have the terms `c z ^ (2g - 2) a ^ j` and allow any additive group of numbers.

## Main results

* `Published2.Links.GenusExpansion.mem_genusGroup_iff`
* `Published2.Links.GenusExpansion.mem_genusExpansions_iff`
-/

open Homfly LMOV

namespace Published2.Links.GenusExpansion

/-- The variable `z` is not zero. -/
theorem genusVariable_ne_zero : genusVariable ≠ 0 := by
  intro h
  have hq : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (.X 1 ^ 2) =
      algebraMap (MvPolynomial (Fin 2) ℚ) AQField 1 := by
    rw [map_pow, map_one]
    change (AQField.q : AQField) ^ 2 = 1
    rw [sq]
    nth_rw 1 [sub_eq_zero.1 h]
    exact Units.inv_mul _
  have h2 := congrArg (MvPolynomial.eval 0)
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField hq)
  simp at h2

/-- **The sums of the proofs** are the products of the official genus expansions with `z²`, for
every subring of the rational numbers. -/
theorem mem_genusGroup_iff (A : Subring ℚ) (x : AQField) :
    x ∈ LMOV.Criterion.genusGroup A ↔
      x / genusVariable ^ 2 ∈ Published2.GenusExpansion.genusExpansions A.toAddSubgroup := by
  have hz := genusVariable_ne_zero
  have h (g : ℕ) :
      genusVariable ^ (2 * g - 2 : ℤ) = genusVariable ^ (2 * g) / genusVariable ^ 2 := by
    rw [zpow_sub₀ hz]
    norm_cast
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨c, hc, g, j, rfl⟩ := hx
      exact AddSubgroup.subset_closure ⟨c, hc, g, j, by rw [h]; ring⟩
    | zero => rw [zero_div]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
    | neg x _ hx => rw [neg_div]; exact neg_mem hx
  · intro hx
    rw [← div_mul_cancel₀ x (pow_ne_zero 2 hz)]
    generalize x / genusVariable ^ 2 = y at hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨c, hc, g, j, rfl⟩ := hx
      refine AddSubgroup.subset_closure ⟨c, hc, g, j, ?_⟩
      rw [h]
      field_simp
    | zero => rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | neg x _ hx => rw [neg_mul]; exact neg_mem hx

/-- **The official genus expansions** are the quotients of the sums of the proofs by `z²`. -/
theorem mem_genusExpansions_iff (A : Subring ℚ) (x : AQField) :
    x ∈ Published2.GenusExpansion.genusExpansions A.toAddSubgroup ↔
      x * genusVariable ^ 2 ∈ LMOV.Criterion.genusGroup A := by
  rw [mem_genusGroup_iff, mul_div_cancel_right₀ _ (pow_ne_zero 2 genusVariable_ne_zero)]

end Published2.Links.GenusExpansion
