/-
The constant-map integral of the resolved conifold.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.ChernClass
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Dimension
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.StringDilaton
import Canon.Lemmas.GopakumarVafa.HodgeRelations
import Canon.Lemmas.TopologicalRecursion.Local.KontsevichWitten.PsiIntegral
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# The constant-map integral `∫ λ_(g-1)^3` over `M̄_g`

By the vanishing of `λ_i` above the genus and Mumford's relation, the linear term in `d` of the
one-part amplitude of the framing `1`, that is of weights `1, 1, -2`, is a multiple of
`∫ ψ λ_(g-1)^3` over `M̄_{g,1}`, and the dilaton equation forgets the point.

* `GopakumarVafa.hodgeNumber_cube_one`: the value over `M̄_{g,1}`.
* `GopakumarVafa.hodgeNumber_cube`: the value over `M̄_g`.
-/

noncomputable section

namespace GopakumarVafa

open Finset GromovWitten MvPolynomial
open scoped Nat

/-- The classes against which every integral over `M̄_{g,n}` with exponents `d` vanishes. -/
def integralKernel (g : ℕ) (d : Multiset ℕ) : Ideal (MvPolynomial ℕ ℚ) where
  carrier := {P | ∀ Q, hodgeNumber g d (P * Q) = 0}
  zero_mem' Q := by rw [zero_mul, ← hodgeNumberLinear_apply, map_zero]
  add_mem' hP hP' Q := by rw [add_mul, hodgeNumber_add, hP, hP', add_zero]
  smul_mem' c P hP Q := by
    rw [smul_eq_mul, mul_comm c P, mul_assoc]
    exact hP _

/-- The integral on classes modulo the kernel. -/
def quotientIntegral (g : ℕ) (d : Multiset ℕ) :
    (MvPolynomial ℕ ℚ ⧸ integralKernel g d) →ₗ[ℚ] ℚ :=
  ((integralKernel g d).restrictScalars ℚ).liftQ (hodgeNumberLinear g d) fun P hP => by
      rw [LinearMap.mem_ker, hodgeNumberLinear_apply, ← mul_one P]
      exact hP 1

theorem quotientIntegral_mk (g : ℕ) (d : Multiset ℕ) (P : MvPolynomial ℕ ℚ) :
    quotientIntegral g d (Ideal.Quotient.mk _ P) = hodgeNumber g d P :=
  hodgeNumberLinear_apply g d P

/-- Mumford's relation holds modulo the kernel. -/
theorem sum_neg_one_pow_mul_mem_integralKernel (g : ℕ) (d : Multiset ℕ) {k : ℕ} (hk : 0 < k) :
    (∑ a ∈ range (k + 1), (-1 : MvPolynomial ℕ ℚ) ^ a * X a * X (k - a)) ∈ integralKernel g d := by
  intro Q
  have h := sum_neg_one_pow_mul_chernClassPolynomial hk.ne'
  simp only [← hodgeNumberLinear_apply, hodgeNumberLinear, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, map_mul, map_sum, map_pow, map_neg, map_one, aeval_X,
    Algebra.algebraMap_self, MvPolynomial.map_id, RingHom.id_apply, mul_assoc]
  rw [h, zero_mul, map_zero]

variable {g : ℕ} (hV : ∀ (d : Multiset ℕ) (i : ℕ) (P : MvPolynomial ℕ ℚ), g < i →
  hodgeNumber g d (X i * P) = 0)
include hV

/-- The classes above the genus are in the kernel. -/
theorem X_mem_integralKernel (d : Multiset ℕ) {i : ℕ} (hi : g < i) :
    (X i : MvPolynomial ℕ ℚ) ∈ integralKernel g d := fun Q => hV d i Q hi

/-- **The integral of `ψ λ_(g-1)^3`** over `M̄_{g,1}`, from the one-part amplitude at framing `1`. -/
theorem hodgeNumber_cube_one (hg : 2 ≤ g)
    (hOne : ∀ d : ℕ, 0 < d →
      (∑ k ∈ range (3 * g + 2), (d : ℚ) ^ k * hodgeNumber g {k}
          (dualHodgePolynomial g (1 : ℚ) * dualHodgePolynomial g 1 * dualHodgePolynomial g (-2))) *
        (d : ℚ) ^ 2 = (-1) ^ g * (discPoly (1 : ℚ) (2 * g)).eval (d : ℚ)) :
    hodgeNumber g {1} (X (g - 1) ^ 3 : MvPolynomial ℕ ℚ) =
      |bernoulli (2 * g)| * |bernoulli (2 * g - 2)| / (2 * g * (2 * g - 2)! : ℚ) := by
  set A := MvPolynomial ℕ ℚ ⧸ integralKernel g {1}
  set q : MvPolynomial ℕ ℚ →+* A := Ideal.Quotient.mk _
  set Λ := dualHodgePolynomial g (1 : ℚ) * dualHodgePolynomial g 1 * dualHodgePolynomial g (-2)
  set c : ℕ → A := fun i => q (X i) with hc
  have hrel : ∀ k, 0 < k → ∑ a ∈ range (k + 1), (-1 : A) ^ a * c a * c (k - a) = 0 := by
    intro k hk
    have h := Ideal.Quotient.eq_zero_iff_mem.2 (sum_neg_one_pow_mul_mem_integralKernel g {1} hk)
    simpa [q, hc, map_sum, map_mul, map_pow] using h
  have hvan : ∀ i, g < i → c i = 0 := fun i hi =>
    Ideal.Quotient.eq_zero_iff_mem.2 (X_mem_integralKernel hV _ hi)
  set F : ℕ → ℕ → ℕ → A := fun i j k => if i + j + k = 3 then
    (1 : A) ^ i * 1 ^ j * (-2) ^ k * (c (g - i) * c (g - j) * c (g - k)) else 0 with hF
  have hrange : ∑ i ∈ range (g + 1), ∑ j ∈ range (g + 1), ∑ k ∈ range (g + 1), F i j k =
      ∑ i ∈ range 4, ∑ j ∈ range 4, ∑ k ∈ range 4, F i j k := by
    rcases hg.eq_or_lt with rfl | hg3
    · have h0 : c 2 * c 2 = 0 := by
        rw [← sq]; exact sq_eq_zero_of_relation (by norm_num) hrel hvan
      simp [hF, sum_range_succ, mul_assoc, mul_left_comm (c 2) (c 0), mul_comm (c 0) (c 2)]
      linear_combination (-((-2 : A) ^ 3 + 2) * c 0) * h0
    · have hsub : range 4 ⊆ range (g + 1) := by intro x hx; simp at hx ⊢; omega
      refine (sum_subset hsub fun i _ hi => ?_).symm.trans (sum_congr rfl fun i _ =>
        (sum_subset hsub fun j _ hj => ?_).symm.trans (sum_congr rfl fun j _ =>
          (sum_subset hsub fun k _ hk => ?_).symm))
      · refine sum_eq_zero fun j _ => sum_eq_zero fun k _ => if_neg ?_
        simp at hi; omega
      · refine sum_eq_zero fun k _ => if_neg ?_
        simp at hj; omega
      · refine if_neg ?_
        simp at hk; omega
  let u : ℕ → ℕ → ℕ → MvPolynomial ℕ ℚ := fun i j k => X (g - i) * X (g - j) * X (g - k)
  have hdual : ∀ w : ℚ, dualHodgePolynomial g w =
      ∑ i ∈ range (g + 1), C ((-1) ^ (g - i) * w ^ i) * X (g - i) := fun w => by
    rw [dualHodgePolynomial, ← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [Nat.add_sub_cancel, Nat.sub_sub_self (by omega)]
  have hΛ : hodgeNumber g {1} Λ = (-1) ^ (g + 1) * quotientIntegral g {1}
      (∑ i ∈ range 4, ∑ j ∈ range 4, ∑ k ∈ range 4, F i j k) := by
    rw [show Λ = _ * _ * _ from rfl, hdual, hdual, sum_mul_sum, ← hrange]
    simp only [sum_mul]
    simp only [mul_sum, hodgeNumber_sum, map_sum]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
    rw [show C ((-1 : ℚ) ^ (g - i) * 1 ^ i) * X (g - i) * (C ((-1) ^ (g - j) * 1 ^ j) * X (g - j)) *
        (C ((-1) ^ (g - k) * (-2) ^ k) * X (g - k)) =
      C ((-1) ^ (g - i + (g - j) + (g - k)) * (-2) ^ k) * u i j k by
        simp only [u, map_mul, map_pow, one_pow, pow_add, map_one]; ring, hodgeNumber_C_mul]
    simp only [mem_range] at hi hj hk
    by_cases h3 : i + j + k = 3
    · have hs : (-1 : ℚ) ^ (g - i + (g - j) + (g - k)) = (-1) ^ (g + 1) :=
        neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega)
      have hq : F i j k = q (C ((-2 : ℚ) ^ k) * u i j k) := by
        rw [hF]
        simp only [if_pos h3, one_pow, one_mul, map_pow, map_neg, map_ofNat, u, map_mul, hc]
      rw [hs, hq, quotientIntegral_mk, hodgeNumber_C_mul]
      ring
    · rw [hF]
      simp only [if_neg h3, map_zero, mul_zero]
      rw [hodgeNumber_eq_zero g {1} (k := g - i + (g - j) + (g - k))
        (((isWeightedHomogeneous_X ℚ id _).mul (isWeightedHomogeneous_X ℚ id _)).mul
          (isWeightedHomogeneous_X ℚ id _)) (by simp; omega), mul_zero]
  set P : Polynomial ℚ :=
    ∑ k ∈ range (3 * g + 2), Polynomial.C (hodgeNumber g {k} Λ) * Polynomial.X ^ k
  have h := cube_value hg hrel hvan (quotientIntegral g {1}) 1 (P := P) ?_ ?_
  · rwa [one_mul, hc, ← map_pow, quotientIntegral_mk] at h
  · rw [one_mul, Polynomial.finsetSum_coeff, sum_eq_single 1]
    · simpa [hF] using hΛ
    · intro k _ hk
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hk), mul_zero]
    · exact fun h => absurd (mem_range.2 (by omega)) h
  · intro d hd
    rw [← hOne d hd, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact congrArg (· * _) (sum_congr rfl fun k _ => mul_comm _ _)

/-- **The constant-map integral** `∫ λ_(g-1)^3` over `M̄_g`. -/
theorem hodgeNumber_cube (hg : 2 ≤ g)
    (hOne : ∀ d : ℕ, 0 < d →
      (∑ k ∈ range (3 * g + 2), (d : ℚ) ^ k * hodgeNumber g {k}
          (dualHodgePolynomial g (1 : ℚ) * dualHodgePolynomial g 1 * dualHodgePolynomial g (-2))) *
        (d : ℚ) ^ 2 = (-1) ^ g * (discPoly (1 : ℚ) (2 * g)).eval (d : ℚ)) :
    hodgeNumber g 0 (X (g - 1) ^ 3 : MvPolynomial ℕ ℚ) =
      |bernoulli (2 * g)| * |bernoulli (2 * g - 2)| /
        (2 * g * (2 * g - 2 : ℕ) * (2 * g - 2)! : ℚ) := by
  have h := hodgeNumber_cube_one hV hg hOne
  rw [show ({1} : Multiset ℕ) = 1 ::ₘ 0 from rfl, hodgeNumber_one_cons_of_psi
    (fun g d => by
      rw [TopologicalRecursion.Local.psiNumber_dilaton g d, dilatonDefect]
      simp) g 0 (fun h => by omega)] at h
  have hne : ((2 * g - 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine mul_left_cancel₀ hne ?_
  rw [Multiset.card_zero, Nat.cast_zero, add_zero] at h
  rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat] at hne ⊢
  rw [h]
  have hne' : (g : ℚ) - 1 ≠ 0 := fun h0 => hne (by linear_combination 2 * h0)
  field_simp

end GopakumarVafa
