/-
The cohomology ring of projective three-space.
-/
import Canon.Lemmas.FurtherTheory.UnitalCohFT.ProjectiveSpaceRing

/-!
# The cohomology ring of projective space, and of projective three-space

The coefficients of the powers of the hyperplane class `ω` in the ring `ℂ[ω]/ω^{n+1}`.  For `n = 3`
the elements without constant and linear coefficients are their own annihilator, so that a product
is known from its factors up to degree one and one further factor at a time.

## Main definitions

* `FurtherTheory.ProjectiveSpaceRing.coeff`: a coefficient.
* `FurtherTheory.ProjectiveSpaceRing.truncation`: the part of degree at most one.

## Main results

* `integral_prod_truncation`: the integral of a product of linear parts.
-/

open Finset Polynomial

noncomputable section

namespace FurtherTheory.ProjectiveSpaceRing

variable {n : ℕ}

/-- The coefficient of `ω^k`. -/
def coeff (n k : ℕ) : ProjectiveSpaceRing n 0 →ₗ[ℂ] ℂ :=
  (integral n 0).comp (LinearMap.mulLeft ℂ (root n 0 ^ (n - k)))

/-- The coefficients of a polynomial. -/
theorem coeff_mk {k : ℕ} (hk : k ≤ n) (p : ℂ[X]) :
    coeff n k (AdjoinRoot.mk _ p) = p.coeff k := by
  have h := congrArg (fun r => Polynomial.coeff r n)
    (modByMonic_add_div (X ^ (n - k) * p) (X ^ (n + 1) - C (0 : ℂ)))
  rw [coeff, LinearMap.comp_apply, LinearMap.mulLeft_apply, root, ← AdjoinRoot.mk_X, ← map_pow,
    ← map_mul, integral, LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk, lcoeff_apply]
  simp only [map_zero, sub_zero, coeff_add, coeff_X_pow_mul'] at h ⊢
  simpa [Nat.sub_sub_self hk] using h

/-- The coefficients of a power of the hyperplane class. -/
theorem coeff_root_pow {k : ℕ} (hk : k ≤ n) (j : ℕ) :
    coeff n k (root n 0 ^ j) = if k = j then 1 else 0 := by
  rw [root, ← AdjoinRoot.mk_X, ← map_pow, coeff_mk hk, coeff_X_pow]

/-- The coefficients of the unit. -/
theorem coeff_one {k : ℕ} (hk : k ≤ n) : coeff n k 1 = if k = 0 then 1 else 0 := by
  simpa using coeff_root_pow hk 0

/-- The constant coefficient of a product. -/
theorem coeff_zero_mul (a b : ProjectiveSpaceRing n 0) :
    coeff n 0 (a * b) = coeff n 0 a * coeff n 0 b := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
  simp only [← map_mul, coeff_mk (Nat.zero_le n), mul_coeff_zero]

/-- The linear coefficient of a product. -/
theorem coeff_one_mul (hn : 1 ≤ n) (a b : ProjectiveSpaceRing n 0) :
    coeff n 1 (a * b) = coeff n 1 a * coeff n 0 b + coeff n 0 a * coeff n 1 b := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
  rw [← map_mul, coeff_mk hn, coeff_mk hn, coeff_mk hn, coeff_mk n.zero_le, coeff_mk n.zero_le,
    mul_coeff_one, add_comm]

/-! ### Three-space -/

/-- Two elements without constant and linear coefficients have product zero. -/
theorem mul_eq_zero_of_coeff {a b : ProjectiveSpaceRing 3 0} (ha : coeff 3 0 a = 0)
    (ha' : coeff 3 1 a = 0) (hb : coeff 3 0 b = 0) (hb' : coeff 3 1 b = 0) : a * b = 0 := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
  rw [coeff_mk (by norm_num)] at ha ha' hb hb'
  have h : ∀ {r : ℂ[X]}, r.coeff 0 = 0 → r.coeff 1 = 0 → X ^ 2 ∣ r := fun h0 h1 =>
    X_pow_dvd_iff.2 fun d hd => by interval_cases d <;> assumption
  rw [← map_mul, AdjoinRoot.mk_eq_zero, map_zero, sub_zero]
  exact (pow_add (X : ℂ[X]) 2 2).dvd.trans (mul_dvd_mul (h ha ha') (h hb hb'))

/-- The part of degree at most one. -/
def truncation : Module.End ℂ (ProjectiveSpaceRing 3 0) :=
  (coeff 3 0).smulRight 1 + (coeff 3 1).smulRight (root 3 0)

/-- The part of degree at most one as a polynomial. -/
theorem truncation_apply (a : ProjectiveSpaceRing 3 0) :
    truncation a = AdjoinRoot.mk _ (C (coeff 3 0 a) + C (coeff 3 1 a) * X) := by
  rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  simp [truncation, Algebra.smul_def]

/-- The hyperplane class has degree one. -/
theorem truncation_root : truncation (root 3 0) = root 3 0 := by
  have h := fun k hk => coeff_root_pow (n := 3) (k := k) hk 1
  simp only [pow_one] at h
  simp [truncation, h]

/-- The other part has no constant and no linear coefficient. -/
theorem coeff_truncation_sub (a : ProjectiveSpaceRing 3 0) :
    coeff 3 0 (truncation a - a) = 0 ∧ coeff 3 1 (truncation a - a) = 0 := by
  rw [map_sub, map_sub, truncation_apply, coeff_mk (by norm_num), coeff_mk (by norm_num)]
  simp [Polynomial.coeff_C]

/-- A linear map that kills the elements without constant and linear coefficients. -/
theorem apply_truncation {W : Type*} [AddCommGroup W] [Module ℂ W]
    {R : ProjectiveSpaceRing 3 0 →ₗ[ℂ] W} (hR : ∀ c, coeff 3 0 c = 0 → coeff 3 1 c = 0 → R c = 0)
    (c : ProjectiveSpaceRing 3 0) : R c = coeff 3 0 c • R 1 + coeff 3 1 c • R (root 3 0) := by
  have h := hR _ (coeff_truncation_sub c).1 (coeff_truncation_sub c).2
  rw [map_sub, sub_eq_zero] at h
  rw [← h, truncation, LinearMap.add_apply, map_add]
  simp

/-- **A product of parts of degree at most one**: the other parts enter one at a time. -/
theorem prod_truncation {n : ℕ} (v : Fin n → ProjectiveSpaceRing 3 0) :
    ∏ i, truncation (v i) =
      ∏ i, v i + ∑ i, ∏ j, Function.update v i (truncation (v i) - v i) j := by
  induction n with
  | zero => simp
  | succ n ih =>
    let w : Fin n → ProjectiveSpaceRing 3 0 := fun i => v i.castSucc
    have hz : (∑ i, ∏ j, Function.update w i (truncation (w i) - w i) j) *
        (truncation (v (Fin.last n)) - v (Fin.last n)) = 0 := by
      rw [sum_mul]
      refine sum_eq_zero fun i _ => ?_
      rw [prod_update_of_mem (mem_univ i), mul_right_comm, mul_eq_zero_of_coeff
        (coeff_truncation_sub _).1 (coeff_truncation_sub _).2 (coeff_truncation_sub _).1
        (coeff_truncation_sub _).2, zero_mul]
    have hu : ∀ i : Fin n,
        ∏ j, Function.update v i.castSucc (truncation (v i.castSucc) - v i.castSucc) j =
          (∏ j, Function.update w i (truncation (w i) - w i) j) * v (Fin.last n) := fun i => by
      rw [Fin.prod_univ_castSucc, Function.update_of_ne (Fin.castSucc_ne_last i).symm]
      congr 1
      exact prod_congr rfl fun j _ =>
        Function.update_apply_of_injective v (Fin.castSucc_injective n) i _ j
    have hl : ∏ j, Function.update v (Fin.last n) (truncation (v (Fin.last n)) - v (Fin.last n)) j =
        (∏ j, w j) * (truncation (v (Fin.last n)) - v (Fin.last n)) := by
      rw [Fin.prod_univ_castSucc, Function.update_self]
      congr 1
      exact prod_congr rfl fun j _ => Function.update_of_ne (Fin.castSucc_ne_last j) _ _
    rw [Fin.prod_univ_castSucc, ih w, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, hl,
      sum_congr rfl fun i _ => hu i, ← sum_mul]
    linear_combination hz

/-- The cubic coefficient of a product of linear polynomials, from those with one factor less. -/
theorem sub_three_mul_coeff_prod {n : ℕ} (a b : Fin (n + 1) → ℂ) :
    (((n + 1 : ℕ) : ℂ) - 3) * (∏ i, (C (a i) + C (b i) * X)).coeff 3 =
      ∑ j, a j * (∏ i, (C (a (j.succAbove i)) + C (b (j.succAbove i)) * X)).coeff 3 := by
  let R : Fin (n + 1) → ℂ[X] := fun j => ∏ i, (C (a (j.succAbove i)) + C (b (j.succAbove i)) * X)
  have hP : ∀ j, ∏ i, (C (a i) + C (b i) * X) = (C (a j) + C (b j) * X) * R j := fun j =>
    Fin.prod_univ_succAbove _ j
  have hd : derivative (∏ i, (C (a i) + C (b i) * X)) = ∑ j, R j * C (b j) := by
    rw [derivative_prod_finset]
    refine sum_congr rfl fun j _ => ?_
    rw [Fin.univ_succAbove _ j, erase_cons, prod_map]
    simp [R]
  have h2 := congrArg (fun q => Polynomial.coeff q 2) hd
  have h3 : ∀ j, (∏ i, (C (a i) + C (b i) * X)).coeff 3 =
      a j * (R j).coeff 3 + (R j).coeff 2 * b j := fun j => by
    rw [hP j, add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_mul, mul_comm (b j)]
  have hs := sum_congr (rfl : (univ : Finset (Fin (n + 1))) = univ) fun j _ => h3 j
  simp only [coeff_derivative, finsetSum_coeff, coeff_mul_C] at h2
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_add_distrib, ← h2] at hs
  linear_combination hs

/-- The cubic coefficient of a product of three linear polynomials. -/
theorem coeff_prod_three (a b : Fin 3 → ℂ) :
    (∏ i, (C (a i) + C (b i) * X)).coeff 3 = ∏ i, b i := by
  have h : ∏ i, (C (a i) + C (b i) * X) = C (b 0 * b 1 * b 2) * X ^ 3 +
      C (a 0 * b 1 * b 2 + b 0 * a 1 * b 2 + b 0 * b 1 * a 2) * X ^ 2 +
      C (a 0 * a 1 * b 2 + a 0 * b 1 * a 2 + b 0 * a 1 * a 2) * X + C (a 0 * a 1 * a 2) := by
    rw [Fin.prod_univ_three]
    simp only [C_add, C_mul]
    ring
  rw [h, Fin.prod_univ_three]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, Polynomial.coeff_C]
  norm_num

/-- **The integral of a product of linear parts.** -/
theorem integral_prod_truncation {n : ℕ} (v : Fin n → ProjectiveSpaceRing 3 0) :
    integral 3 0 (∏ i, truncation (v i)) =
      (∏ i, (C (coeff 3 0 (v i)) + C (coeff 3 1 (v i)) * X)).coeff 3 := by
  have h : ∀ a, integral 3 0 a = coeff 3 3 a := fun a => by simp [coeff]
  simp only [truncation_apply]
  rw [← map_prod, h, coeff_mk le_rfl]

end FurtherTheory.ProjectiveSpaceRing
