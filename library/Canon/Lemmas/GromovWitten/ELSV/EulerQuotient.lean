/-
The quotient of Euler classes in the formula of Ekedahl, Lando, Shapiro and Vainshtein.
-/
import Canon.Lemmas.GromovWitten.Main
import Canon.Lemmas.StableMappingClass.Recon.Givental.PsiIntegral

/-!
# The quotient of two equivariant Euler classes

The polar parts of orders `w i` at the marked points form a bundle over `M̄_{g,n}` with an action of
the circle.  The pairs of a functional on the regular differentials and a monic polynomial of degree
`r` without its next term form another one.  A class `a` whose product with the Euler class of the
first is the Euler class of the second has as integral `r!` times the right-hand side of the formula
of Ekedahl, Lando, Shapiro and Vainshtein.

## Main definitions

* `GromovWitten.polarEuler`, `GromovWitten.branchEuler`: the two Euler classes.

## Main results

* `GromovWitten.isUnit_polarEuler`: there is such a class `a`.
* `GromovWitten.integral_eq_of_mul_polarEuler_eq`: its integral.
-/

open ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon
open Finset
open scoped Nat

noncomputable section

namespace GromovWitten

variable (M : ModuliIntersectionData.{1}) (lam : ∀ g n, ℕ → evenRing (M.space g n))

/-- The **Euler class of the bundle of polar parts** of orders `w i`: the tangent vector at the
`i`-th marked point has the weight `m / w i`, the coefficients have the weights `m j / w i`. -/
def polarEuler (g : ℕ) {n : ℕ} (w : Fin n → ℕ+) (m : ℂ) : evenRing (M.space g n) :=
  ∏ i, ((algebraMap ℂ _ (m / (w i : ℕ)) - evenPsi M i) *
    ∏ j ∈ Ico 1 (w i : ℕ), algebraMap ℂ _ (m * j / (w i : ℕ)))

/-- The **Euler class of the dual Hodge bundle** of weight `m` together with numbers of the weights
`2m, …, rm`. -/
def branchEuler (g n r : ℕ) (m : ℂ) : evenRing (M.space g n) :=
  (∑ j ∈ range (g + 1), algebraMap ℂ _ ((-1) ^ j * m ^ (g - j)) * lam g n j) *
    ∏ k ∈ Ico 2 (r + 1), algebraMap ℂ _ (k * m)

variable {M lam} {g n : ℕ}

/-- The numbers in the Euler class of the polar parts. -/
theorem prod_Ico_mul_div (m : ℂ) (w : ℕ+) :
    m / (w : ℕ) * ∏ j ∈ Ico 1 (w : ℕ), m * j / (w : ℕ) =
      (m / (w : ℕ)) ^ (w : ℕ) * (((w : ℕ) - 1)! : ℂ) := by
  obtain ⟨k, hk⟩ : ∃ k, (w : ℕ) = k + 1 := ⟨(w : ℕ) - 1, by have := w.pos; omega⟩
  rw [hk, Nat.add_sub_cancel, pow_succ', mul_assoc, ← prod_Ico_id_eq_factorial, Nat.cast_prod]
  congr 1
  simp only [mul_div_right_comm m, prod_mul_distrib, prod_const, Nat.card_Ico, Nat.add_sub_cancel]

/-- The numbers `2m, …, rm`. -/
theorem prod_Ico_two_mul (m : ℂ) (r : ℕ) :
    ∏ k ∈ Ico 2 (r + 2), (k : ℂ) * m = ((r + 1)! : ℂ) * m ^ r := by
  rw [prod_mul_distrib, prod_const, Nat.card_Ico, Nat.add_sub_cancel, ← prod_Ico_id_eq_factorial,
    Nat.cast_prod, prod_eq_prod_Ico_succ_bot (by omega : 1 < r + 1 + 1), Nat.cast_one, one_mul]

section

variable (hM : M.IsDeligneMumford) (h : 2 < 2 * g + n)
include hM h

/-- Powers of a cotangent line class above the dimension vanish. -/
theorem evenPsi_pow_eq_zero (i : Fin n) : evenPsi M (g := g) i ^ (3 * g + n) = 0 :=
  Subtype.ext (eq_zero_of_isPureDegree_gt hM h (IsPureDegree.pow ⟨_, rfl⟩ (3 * g + n)) (by omega))

/-- The inverse of a factor of the Euler class of the polar parts. -/
theorem one_sub_mul_sum_evenPsi (x : ℂ) (i : Fin n) :
    (1 - algebraMap ℂ _ x * evenPsi M (g := g) i) *
      ∑ k ∈ range (3 * g + n), (algebraMap ℂ _ x * evenPsi M i) ^ k = 1 := by
  rw [mul_neg_geom_sum, mul_pow, evenPsi_pow_eq_zero hM h, mul_zero, sub_zero]

omit hM h in
/-- The Euler class of the polar parts as a number times factors with constant part one. -/
theorem polarEuler_eq (w : Fin n → ℕ+) {m : ℂ} (hm : m ≠ 0) :
    polarEuler M g w m =
      algebraMap ℂ _ (∏ i, (m / (w i : ℕ)) ^ (w i : ℕ) * (((w i : ℕ) - 1)! : ℂ)) *
        ∏ i, (1 - algebraMap ℂ _ ((w i : ℕ) / m) * evenPsi M i) := by
  rw [polarEuler, map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hw : ((w i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (w i).ne_zero
  have e : algebraMap ℂ (evenRing (M.space g n)) (m / (w i : ℕ)) *
      algebraMap ℂ _ ((w i : ℕ) / m) = 1 := by
    rw [← map_mul, div_mul_div_cancel₀ hw, div_self hm, map_one]
  rw [← prod_Ico_mul_div, map_mul, map_prod]
  linear_combination (∏ j ∈ Ico 1 (w i : ℕ), algebraMap ℂ (evenRing (M.space g n))
    (m * j / (w i : ℕ))) * evenPsi M i * e

/-- The inverse of the factors with constant part one. -/
theorem prod_one_sub_mul_sum (x : Fin n → ℂ) :
    (∏ i, (1 - algebraMap ℂ _ (x i) * evenPsi M (g := g) i)) *
      ∑ K ∈ Fintype.piFinset fun _ : Fin n => range (3 * g + n),
        algebraMap ℂ _ (∏ i, x i ^ K i) * ∏ i, evenPsi M i ^ K i = 1 := by
  have e : ∑ K ∈ Fintype.piFinset fun _ : Fin n => range (3 * g + n),
      algebraMap ℂ _ (∏ i, x i ^ K i) * ∏ i, evenPsi M (g := g) i ^ K i =
        ∏ i, ∑ k ∈ range (3 * g + n), (algebraMap ℂ _ (x i) * evenPsi M i) ^ k := by
    rw [prod_univ_sum]
    refine sum_congr rfl fun K _ => ?_
    simp only [mul_pow, prod_mul_distrib, map_prod, map_pow]
  rw [e, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => one_sub_mul_sum_evenPsi hM h (x i) i

/-- **The Euler class of the polar parts is a unit.** -/
theorem isUnit_polarEuler (w : Fin n → ℕ+) {m : ℂ} (hm : m ≠ 0) :
    IsUnit (polarEuler M g w m) := by
  rw [polarEuler_eq w hm]
  refine (IsUnit.map _ (isUnit_iff_ne_zero.2 (prod_ne_zero_iff.2 fun i _ => ?_))).mul
    (IsUnit.of_mul_eq_one _ (prod_one_sub_mul_sum hM h _))
  exact mul_ne_zero (pow_ne_zero _ (div_ne_zero hm (Nat.cast_ne_zero.2 (w i).ne_zero)))
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))

/-- **The integral of the quotient of the Euler classes.** -/
theorem integral_eq_of_mul_polarEuler_eq (H : IsHodgeFamily M lam) (w : Fin n → ℕ+) {m : ℂ}
    (hm : m ≠ 0) {r : ℕ} (hr : r + 2 = 2 * g + n + ∑ i, (w i : ℕ)) {a : evenRing (M.space g n)}
    (ha : a * polarEuler M g w m = branchEuler M lam g n r m) :
    M.integral g n a = (r ! : ℂ) * ((∏ i, ((w i : ℕ) : ℂ) ^ (w i : ℕ) / (((w i : ℕ) - 1)! : ℂ)) *
      ∑ K ∈ Fintype.piFinset fun _ : Fin n => range (3 * g + n), (∏ i, ((w i : ℕ) : ℂ) ^ K i) *
        ∑ j ∈ range (g + 1), (-1) ^ j * lambdaIntegral M lam g j K) := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  have hw : ∀ i, ((w i : ℕ) : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (w i).ne_zero
  have hf : ∀ i, (((w i : ℕ) - 1)! : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  set c : ℂ := ∏ i, (m / (w i : ℕ)) ^ (w i : ℕ) * (((w i : ℕ) - 1)! : ℂ) with hc
  have hc0 : c ≠ 0 := prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (pow_ne_zero _ (div_ne_zero hm (hw i))) (hf i)
  let L : evenRing (M.space g n) →ₗ[ℂ] ℂ := M.integral g n ∘ₗ (evenRing _).val.toLinearMap
  have hL : ∀ (x : ℂ) b, L (algebraMap ℂ _ x * b) = x * L b := fun x b => by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  -- the class is the product with the inverse
  have key : a = algebraMap ℂ _ (c⁻¹ * (((q + 1)! : ℂ) * m ^ q)) *
      ∑ K ∈ Fintype.piFinset fun _ : Fin n => range (3 * g + n), ∑ j ∈ range (g + 1),
        algebraMap ℂ _ ((∏ i, ((w i : ℕ) / m) ^ K i) * ((-1) ^ j * m ^ (g - j))) *
          ((∏ i, evenPsi M i ^ K i) * lam g n j) := by
    have hP := prod_one_sub_mul_sum hM h fun i => (w i : ℕ) / m
    have e : algebraMap ℂ (evenRing (M.space g n)) c * algebraMap ℂ _ c⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
    have hSG : ∑ K ∈ Fintype.piFinset fun _ : Fin n => range (3 * g + n), ∑ j ∈ range (g + 1),
        algebraMap ℂ _ ((∏ i, ((w i : ℕ) / m) ^ K i) * ((-1) ^ j * m ^ (g - j))) *
          ((∏ i, evenPsi M i ^ K i) * lam g n j) =
        (∑ K ∈ Fintype.piFinset fun _ : Fin n => range (3 * g + n),
          algebraMap ℂ _ (∏ i, ((w i : ℕ) / m) ^ K i) * ∏ i, evenPsi M i ^ K i) *
            ∑ j ∈ range (g + 1), algebraMap ℂ _ ((-1) ^ j * m ^ (g - j)) * lam g n j := by
      rw [sum_mul_sum]
      refine sum_congr rfl fun K _ => sum_congr rfl fun j _ => ?_
      rw [map_mul]
      ring
    rw [polarEuler_eq w hm, branchEuler, ← map_prod, prod_Ico_two_mul, ← hc] at ha
    rw [hSG, map_mul]
    linear_combination algebraMap ℂ _ c⁻¹ *
      (∑ K ∈ Fintype.piFinset fun _ : Fin n => range (3 * g + n),
        algebraMap ℂ _ (∏ i, ((w i : ℕ) / m) ^ K i) * ∏ i, evenPsi M i ^ K i) * ha -
      a * (∏ i, (1 - algebraMap ℂ _ ((w i : ℕ) / m) * evenPsi M i)) *
        (∑ K ∈ Fintype.piFinset fun _ : Fin n => range (3 * g + n),
          algebraMap ℂ _ (∏ i, ((w i : ℕ) / m) ^ K i) * ∏ i, evenPsi M i ^ K i) * e - a * hP
  have hLa : M.integral g n a = c⁻¹ * (((q + 1)! : ℂ) * m ^ q) *
      ∑ K ∈ Fintype.piFinset fun _ : Fin n => range (3 * g + n), ∑ j ∈ range (g + 1),
        (∏ i, ((w i : ℕ) / m) ^ K i) * ((-1) ^ j * m ^ (g - j)) * lambdaIntegral M lam g j K := by
    refine (congrArg L key).trans ?_
    rw [hL, map_sum]
    refine congrArg _ (sum_congr rfl fun K _ => ?_)
    rw [map_sum]
    exact sum_congr rfl fun j _ => hL _ _
  rw [hLa, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun K _ => ?_
  rw [mul_sum, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  by_cases hd : ∑ i, K i + j + 3 = 3 * g + n
  swap
  · rw [lambdaIntegral_eq_zero hM H h hd]
    simp only [mul_zero]
  -- the powers of `m` cancel
  have e1 : c⁻¹ * m ^ ∑ i, (w i : ℕ) =
      ∏ i, ((w i : ℕ) : ℂ) ^ (w i : ℕ) / (((w i : ℕ) - 1)! : ℂ) := by
    rw [hc, ← prod_inv_distrib, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have := hw i
    have := hf i
    rw [div_pow]
    field_simp
  have e2 : (∏ i, ((w i : ℕ) / m) ^ K i) * m ^ ∑ i, K i = ∏ i, ((w i : ℕ) : ℂ) ^ K i := by
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [← mul_pow, div_mul_cancel₀ _ hm]
  have e3 : m ^ q * m ^ (g - j) = m ^ (∑ i, (w i : ℕ)) * m ^ ∑ i, K i := by
    have := mem_range.1 hj
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  linear_combination (((q + 1)! : ℂ) * (-1) ^ j * lambdaIntegral M lam g j K) *
    (c⁻¹ * (∏ i, ((w i : ℕ) / m) ^ K i) * e3 + (∏ i, ((w i : ℕ) / m) ^ K i) * m ^ (∑ i, K i) * e1 +
      (∏ i, ((w i : ℕ) : ℂ) ^ (w i : ℕ) / (((w i : ℕ) - 1)! : ℂ)) * e2)

end

end GromovWitten
