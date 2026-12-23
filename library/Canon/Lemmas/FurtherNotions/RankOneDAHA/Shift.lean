/-
The affine reflection of the quantum torus in the rank-one double affine Hecke algebra.
-/
import Canon.Lemmas.DAHA.RankOne.HeckeBasis

/-!
# The affine reflection in the image of the double affine Hecke algebra

Every element of the image of the rank-one double affine Hecke algebra in `D_q` is a sum of
polynomials in `X` times alternating words in `T₁` and `T₀`, in one way. The affine reflection `s Y`
is such a sum only when `T₀` is a multiple of it, for `t₁² = t₂² = 1`.

## Main definitions

* `FurtherNotions.RankOneDAHA.ofCoefficients`: the sum with given coefficients.

## Main results

* `FurtherNotions.RankOneDAHA.injective_ofCoefficients`: the coefficients are determined.
* `FurtherNotions.RankOneDAHA.sq_eq_one_of_reflection_mem`: the affine reflection.
-/

open Skein LaurentPolynomial DAHA.RankOne

noncomputable section

namespace FurtherNotions.RankOneDAHA

variable {R : Type*} [CommRing R]

/-- The coefficients of a Laurent polynomial times a monomial. -/
theorem coeff_mul_T (f : R[T;T⁻¹]) (j n : ℤ) : (f * T j).coeff n = f.coeff (n - j) := by
  refine (AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (n - j) fun m _ => ?_).trans (mul_one _)
  constructor <;> intro h <;> omega

/-- When `a X⁻¹ + b + c X` with nonzero ends divides `a' X⁻¹ + c' X`, the quotient is constant. -/
theorem coeff_zero_of_mul_eq [NoZeroDivisors R] {a b c a' c' : R} (ha : a ≠ 0) (hc : c ≠ 0)
    {f : R[T;T⁻¹]} (h : (a • T (-1) + b • T 0 + c • T 1) * f = a' • T (-1) + c' • T 1) :
    a * f.coeff 0 = a' ∧ b * f.coeff 0 = 0 ∧ c * f.coeff 0 = c' := by
  have hn : ∀ n, a * f.coeff (n + 1) + b * f.coeff n + c * f.coeff (n - 1) =
      (if -1 = n then a' else 0) + if 1 = n then c' else 0 := fun n => by
    have h1 := congrArg (fun g : R[T;T⁻¹] => g.coeff n) h
    simpa [add_mul, coeff_mul_T] using h1
  have hs : ∀ n, n ∈ f.coeff.support → n = 0 := by
    intro n hfn
    obtain ⟨M, hM, hmax⟩ := f.coeff.support.exists_max_image id ⟨n, hfn⟩
    obtain ⟨m, hm, hmin⟩ := f.coeff.support.exists_min_image id ⟨n, hfn⟩
    have h0 : ∀ i, M < i ∨ i < m → f.coeff i = 0 := fun i hi => by
      by_contra h1
      have h2 := hmax i (Finsupp.mem_support_iff.2 h1)
      have h3 := hmin i (Finsupp.mem_support_iff.2 h1)
      simp only [id] at h2 h3
      omega
    have hM0 : M ≤ 0 := by
      by_contra h1
      have h2 := hn (M + 1)
      rw [h0 _ (Or.inl (by omega)), h0 _ (Or.inl (by omega)), if_neg (by omega), if_neg (by omega),
        add_sub_cancel_right, mul_zero, mul_zero, zero_add, zero_add] at h2
      exact Finsupp.mem_support_iff.1 hM ((mul_eq_zero.1 h2).resolve_left hc)
    have hm0 : 0 ≤ m := by
      by_contra h1
      have h2 := hn (m - 1)
      rw [h0 (m - 1) (Or.inr (by omega)), h0 (m - 1 - 1) (Or.inr (by omega)), if_neg (by omega),
        if_neg (by omega), sub_add_cancel, mul_zero, mul_zero, add_zero, add_zero, add_zero] at h2
      exact Finsupp.mem_support_iff.1 hm ((mul_eq_zero.1 h2).resolve_left ha)
    have h2 := hmax n hfn
    have h3 := hmin n hfn
    simp only [id] at h2 h3
    omega
  have h0 : ∀ n, n ≠ 0 → f.coeff n = 0 := fun n h0 =>
    Finsupp.notMem_support_iff.1 fun h1 => h0 (hs n h1)
  refine ⟨?_, ?_, ?_⟩
  · simpa [h0 (-1) (by decide), h0 (-2) (by decide)] using hn (-1)
  · simpa [h0 1 (by decide), h0 (-1) (by decide)] using hn 0
  · simpa [h0 1 (by decide), h0 2 (by decide)] using hn 1

variable [IsDomain R] (q t₁ t₂ t₃ t₄ : Rˣ)

/-- The sum of the polynomials `c k` in `X` times the alternating words with numbers `k` in `T₁` and
`T₀`. -/
def ofCoefficients : (ℤ →₀ R[T;T⁻¹]) →ₗ[R] DifferenceAlgebra R q :=
  Finsupp.lsum R fun k => (LinearMap.mulRight R (heckeWord (demazureLusztigOperator q t₃ t₄)
    (affineHeckeOperator q t₁ t₂) k)).comp ((toDifferenceAlgebra q).comp (evalX q)).toLinearMap

/-- The value at one coefficient. -/
theorem ofCoefficients_single (k : ℤ) (f : R[T;T⁻¹]) :
    ofCoefficients q t₁ t₂ t₃ t₄ (Finsupp.single k f) = toDifferenceAlgebra q (evalX q f) *
      heckeWord (demazureLusztigOperator q t₃ t₄) (affineHeckeOperator q t₁ t₂) k :=
  Finsupp.lsum_single R _ k f

/-- Multiplying by a polynomial multiplies the coefficients. -/
theorem evalX_mul_ofCoefficients (f : R[T;T⁻¹]) (c : ℤ →₀ R[T;T⁻¹]) :
    toDifferenceAlgebra q (evalX q f) * ofCoefficients q t₁ t₂ t₃ t₄ c =
      ofCoefficients q t₁ t₂ t₃ t₄ (f • c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, mul_add, ha, hb, smul_add, map_add]
  | single k g =>
    rw [Finsupp.smul_single, ofCoefficients_single, ofCoefficients_single, smul_eq_mul, map_mul,
      map_mul, mul_assoc]

omit [IsDomain R] in
/-- The coefficients are combinations of the monomials. -/
theorem exists_linearCombination_eq (c : ℤ →₀ R[T;T⁻¹]) : ∃ l : ℤ × ℤ →₀ R,
    Finsupp.linearCombination R (fun p => Finsupp.single p.2 (T p.1)) l = c := by
  rw [← LinearMap.mem_range, Finsupp.range_linearCombination]
  induction c using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | single k f =>
    induction f using LaurentPolynomial.induction_on' with
    | add f g hf hg => rw [Finsupp.single_add]; exact add_mem hf hg
    | C_mul_T m a =>
      rw [← smul_eq_C_mul, ← Finsupp.smul_single]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(m, k), rfl⟩)

/-- The sum of the monomials times words is the sum with the combined coefficients. -/
theorem ofCoefficients_linearCombination (l : ℤ × ℤ →₀ R) :
    ofCoefficients q t₁ t₂ t₃ t₄
        (Finsupp.linearCombination R (fun p => Finsupp.single p.2 (T p.1)) l) =
      Finsupp.linearCombination R (fun p : ℤ × ℤ => toDifferenceAlgebra q (evalX q (T p.1)) *
        heckeWord (demazureLusztigOperator q t₃ t₄) (affineHeckeOperator q t₁ t₂) p.2) l := by
  rw [Finsupp.apply_linearCombination]
  exact congrArg (fun v => Finsupp.linearCombination R v l)
    (funext fun p => ofCoefficients_single q t₁ t₂ t₃ t₄ p.2 (T p.1))

/-- The coefficients are determined by the sum. -/
theorem injective_ofCoefficients : Function.Injective (ofCoefficients q t₁ t₂ t₃ t₄) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  obtain ⟨l, rfl⟩ := exists_linearCombination_eq c
  rw [ofCoefficients_linearCombination] at hc
  rw [linearIndependent_iff.1 (linearIndependent_monomial_mul_heckeWord q t₁ t₂ t₃ t₄) l hc,
    map_zero]

/-- The operator `T₀`, with its denominator removed, is a multiple of the affine reflection. -/
theorem evalX_mul_affineHeckeOperator :
    toDifferenceAlgebra q (evalX q (((q⁻¹ : Rˣ) : R) • T (-1) - (q : R) • T 1)) *
          affineHeckeOperator q t₁ t₂ +
        toDifferenceAlgebra q
          (evalX q (((q : R) * (t₁ - ↑t₁⁻¹)) • T 1 + ((t₂ : R) - ↑t₂⁻¹) • T 0)) =
      toDifferenceAlgebra q (evalX q (((t₁ * q⁻¹ : Rˣ) : R) • T (-1) + ((t₂ : R) - ↑t₂⁻¹) • T 0 +
        (-((q * t₁⁻¹ : Rˣ) : R)) • T 1)) * toDifferenceAlgebra q (s q * Y q) := by
  have hp : ((t₁ * q⁻¹ : Rˣ) : R) • T (-1) + ((t₂ : R) - ↑t₂⁻¹) • T 0 +
      (-((q * t₁⁻¹ : Rˣ) : R)) • T 1 = (t₁ : R) • operatorDenominator q +
        operatorNumerator q ((t₁ : R) - ↑t₁⁻¹) ((t₂ : R) - ↑t₂⁻¹) := by
    rw [operatorDenominator, operatorNumerator, Units.val_mul, Units.val_mul]
    module
  obtain ⟨-, hu⟩ := toDifferenceAlgebra_evalX_mul_overPolynomial q (operatorDenominator q)
    (operatorDenominator_ne_zero q)
  have hc : Commute (toDifferenceAlgebra q (evalX q (operatorDenominator q)))
      (toDifferenceAlgebra q (evalX q
        (operatorNumerator q ((t₁ : R) - ↑t₁⁻¹) ((t₂ : R) - ↑t₂⁻¹)))) :=
    ((Commute.all _ _).map (evalX q)).map (toDifferenceAlgebra q)
  have hT : affineHeckeOperator q t₁ t₂ = (t₁ : R) • toDifferenceAlgebra q (s q * Y q) -
      toDifferenceAlgebra q (evalX q (operatorNumerator q ((t₁ : R) - ↑t₁⁻¹)
          ((t₂ : R) - ↑t₂⁻¹))) *
        overPolynomial q (operatorDenominator q) (operatorDenominator_ne_zero q) *
        (1 - toDifferenceAlgebra q (s q * Y q)) := rfl
  change toDifferenceAlgebra q (evalX q (operatorDenominator q)) * _ +
    toDifferenceAlgebra q (evalX q
      (operatorNumerator q ((t₁ : R) - ↑t₁⁻¹) ((t₂ : R) - ↑t₂⁻¹))) = _
  rw [hp, hT, map_add (evalX q), map_smul (evalX q), map_add (toDifferenceAlgebra q),
    map_smul (toDifferenceAlgebra q), mul_sub, mul_smul_comm, ← mul_assoc, ← mul_assoc, hc.eq,
    mul_assoc _ _ (overPolynomial q _ _), hu, mul_one, add_mul, smul_mul_assoc, mul_sub, mul_one]
  abel

/-- **The affine reflection `s Y`** is a combination of the monomials times words only when the
squares of `t₁` and `t₂` are `1`. -/
theorem sq_eq_one_of_reflection_mem
    (h : toDifferenceAlgebra q (s q * Y q) ∈ Submodule.span R (Set.range fun p : ℤ × ℤ =>
      toDifferenceAlgebra q (evalX q (T p.1)) *
        heckeWord (demazureLusztigOperator q t₃ t₄) (affineHeckeOperator q t₁ t₂) p.2)) :
    t₁ ^ 2 = 1 ∧ t₂ ^ 2 = 1 := by
  obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h
  obtain ⟨c, hg⟩ : ∃ c, toDifferenceAlgebra q (s q * Y q) = ofCoefficients q t₁ t₂ t₃ t₄ c :=
    ⟨_, hl.symm.trans (ofCoefficients_linearCombination q t₁ t₂ t₃ t₄ l).symm⟩
  have key := evalX_mul_affineHeckeOperator q t₁ t₂
  have h0 := ofCoefficients_single q t₁ t₂ t₃ t₄ 0
    (((q : R) * (t₁ - ↑t₁⁻¹)) • T 1 + ((t₂ : R) - ↑t₂⁻¹) • T 0)
  have h1 := ofCoefficients_single q t₁ t₂ t₃ t₄ (-1) (((q⁻¹ : Rˣ) : R) • T (-1) - (q : R) • T 1)
  rw [heckeWord_zero, mul_one] at h0
  rw [show heckeWord (demazureLusztigOperator q t₃ t₄) (affineHeckeOperator q t₁ t₂) (-1) =
    affineHeckeOperator q t₁ t₂ by simp [heckeWord]] at h1
  rw [hg, evalX_mul_ofCoefficients, ← h0, ← h1, ← map_add] at key
  have e := DFunLike.congr_fun (injective_ofCoefficients q t₁ t₂ t₃ t₄ key) (-1)
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide), add_zero,
    Finsupp.smul_apply, smul_eq_mul] at e
  obtain ⟨e1, e2, e3⟩ := coeff_zero_of_mul_eq (t₁ * q⁻¹).ne_zero
    (neg_ne_zero.2 (q * t₁⁻¹).ne_zero) (a' := ((q⁻¹ : Rˣ) : R)) (c' := -(q : R))
    (e.symm.trans (by rw [neg_smul, sub_eq_add_neg]))
  generalize (c (-1)).coeff 0 = r at e1 e2 e3
  have h3 : (t₁ : R) * r = 1 := by
    have h4 := congrArg ((q : R) * ·) e1
    simp only [Units.val_mul] at h4
    rw [q.mul_inv] at h4
    linear_combination h4 - (t₁ : R) * r * q.mul_inv
  have h4 : ((t₁⁻¹ : Rˣ) : R) * r = 1 := by
    have h5 := congrArg (((q⁻¹ : Rˣ) : R) * ·) e3
    simp only [Units.val_mul] at h5
    linear_combination -h5 - (((t₁⁻¹ : Rˣ) : R) * r - 1) * q.inv_mul
  have hr : r ≠ 0 := right_ne_zero_of_mul_eq_one h3
  refine ⟨Units.ext ?_, Units.ext ?_⟩
  · have h5 := mul_right_cancel₀ hr (h3.trans h4.symm)
    rw [sq, Units.val_mul, Units.val_one]
    nth_rewrite 2 [h5]
    exact t₁.mul_inv
  · have h5 := sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_right hr)
    rw [sq, Units.val_mul, Units.val_one]
    nth_rewrite 2 [h5]
    exact t₂.mul_inv

end FurtherNotions.RankOneDAHA

end
