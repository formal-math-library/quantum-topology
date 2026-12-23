/-
Exponential factors common to series whose variables have sum zero.
-/
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# A common exponential factor

Let `T n` be elements of a module, one for each family `n` of natural numbers, such that raising one
of the numbers in a set `s` by one, for each of them in turn, gives elements with sum zero.  In a
sum of the `T n` with coefficients taken from power series `f h`, the series `f h` with `h` in `s`
may be multiplied by `e ^ x`.

## Main result

* `FurtherTheorems.LoopExpansion.sum_mul_exp`.
-/

noncomputable section

namespace FurtherTheorems.LoopExpansion

open Finset

variable {k H A : Type*} [CommRing k] [Algebra ℚ k] [Fintype H] [DecidableEq H] [AddCommGroup A]
  [Module k A]

/-- The sum over the families of numbers with sum `d`. -/
theorem sum_filter_eq_sum_finsuppAntidiag (F : (H → ℕ) → A) (d : ℕ) :
    ∑ n ∈ (Fintype.piFinset fun _ : H => range (d + 1)) with ∑ h, n h = d, F n =
      ∑ n ∈ finsuppAntidiag univ d, F n := by
  refine (Finset.sum_equiv Finsupp.equivFunOnFinite (fun n => ?_) fun n _ => rfl).symm
  simp only [mem_finsuppAntidiag, mem_filter, Fintype.mem_piFinset, mem_range, subset_univ,
    and_true, Finsupp.equivFunOnFinite_apply]
  exact ⟨fun h => ⟨fun x => Nat.lt_succ_of_le (h ▸ single_le_sum (fun _ _ => Nat.zero_le _)
    (mem_univ x)), h⟩, fun h => h.2⟩

/-- A product of exponentials. -/
theorem prod_rescale_exp {R ι : Type*} [CommRing R] [Algebra ℚ R] (s : Finset ι) (a : ι → R) :
    ∏ i ∈ s, PowerSeries.rescale (a i) (PowerSeries.exp R) =
      PowerSeries.rescale (∑ i ∈ s, a i) (PowerSeries.exp R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, ih, PowerSeries.exp_mul_exp_eq_exp_add]

/-- **A common exponential factor.** -/
theorem sum_mul_exp (T : (H → ℕ) → A) (s : Finset H)
    (hT : ∀ n : H → ℕ, ∑ h ∈ s, T (n + Pi.single h 1) = 0) (f : H → PowerSeries k) (d : ℕ) :
    ∑ n ∈ (Fintype.piFinset fun _ : H => range (d + 1)) with ∑ h, n h = d,
        (∏ h, PowerSeries.coeff (n h) (if h ∈ s then PowerSeries.exp k * f h else f h)) • T n =
      ∑ n ∈ (Fintype.piFinset fun _ : H => range (d + 1)) with ∑ h, n h = d,
        (∏ h, PowerSeries.coeff (n h) (f h)) • T n := by
  let τ : MvPolynomial H k →ₗ[k] A := (MvPolynomial.basisMonomials H k).constr k fun m => T m
  have hτ : ∀ m c, τ (MvPolynomial.monomial m c) = c • T m := fun m c => by
    have h : MvPolynomial.monomial m c = c • MvPolynomial.basisMonomials H k m := by
      rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [h, map_smul, Module.Basis.constr_basis]
  let φ : (H → PowerSeries k) → PowerSeries (MvPolynomial H k) := fun g =>
    ∏ h, PowerSeries.rescale (MvPolynomial.X h) (PowerSeries.map MvPolynomial.C (g h))
  have hφ : ∀ g, ∑ n ∈ (Fintype.piFinset fun _ : H => range (d + 1)) with ∑ h, n h = d,
      (∏ h, PowerSeries.coeff (n h) (g h)) • T n = τ (PowerSeries.coeff d (φ g)) := fun g => by
    rw [sum_filter_eq_sum_finsuppAntidiag fun n => (∏ h, PowerSeries.coeff (n h) (g h)) • T n,
      PowerSeries.coeff_prod, map_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [← hτ, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_prod,
      ← prod_mul_distrib]
    simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_map, mul_comm]
  have hz : ∀ q, τ ((∑ h ∈ s, MvPolynomial.X h) * q) = 0 := fun q => by
    induction q using MvPolynomial.induction_on' with
    | monomial m c =>
      simp only [sum_mul, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, map_sum, hτ]
      rw [← smul_sum, sum_congr rfl fun h _ => congrArg T (?_ : _ = ⇑m + Pi.single h 1), hT,
        smul_zero]
      rw [add_comm, Finsupp.coe_add, Finsupp.single_eq_pi_single]
    | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]
  rw [hφ, hφ]
  have hexp : φ (fun h => if h ∈ s then PowerSeries.exp k * f h else f h) =
      PowerSeries.rescale (∑ h ∈ s, MvPolynomial.X h) (PowerSeries.exp (MvPolynomial H k)) *
        φ f := by
    rw [← prod_rescale_exp, ← Fintype.prod_ite_mem, ← prod_mul_distrib]
    refine prod_congr rfl fun h _ => ?_
    beta_reduce
    split_ifs
    · rw [map_mul, map_mul, PowerSeries.map_exp]
    · rw [one_mul]
  rw [hexp, PowerSeries.coeff_mul, map_sum, sum_eq_single (0, d)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := Nat.exists_eq_succ_of_ne_zero fun hi => hne (by
      have := mem_antidiagonal.1 hij
      simp_all)
    rw [PowerSeries.coeff_rescale, pow_succ', mul_assoc, mul_assoc, hz]
  · simp

end FurtherTheorems.LoopExpansion

end
