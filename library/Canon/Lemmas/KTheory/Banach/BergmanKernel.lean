/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Gaussian moments on the complex plane `ℂ²` and the reproducing kernel in degree `N`

For the Gaussian weight `exp (-|η|²)` on `ℂ²` the monomials `η₀^k η₁^(N-k)` are orthogonal, with
square norms `π² k! (N-k)!`, so that the kernel `⟨η, ξ⟩^N / (π² N!)` reproduces the homogeneous
polynomials of degree `N`.  The estimates below say that in even degree this kernel is bounded
as an operator on functions with the norm `sup |s η| / |η|^N`, and that it concentrates at the
line through `ξ` as the degree grows.

## Main results

* `KTheory.Bergman.integral_monomial`: the square norms of the monomials.
* `KTheory.Bergman.integral_monomial_eq_zero`: their orthogonality, for any invariant weight.
* `KTheory.Bergman.integral_monomial_div_sq`: the moments with a factor `|η|⁻²`.
* `KTheory.Bergman.integral_kernel_le`: the bound on the kernel in even degree.
-/

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate

namespace KTheory.Bergman

/-- The square of the Euclidean norm on `ℂ²`. -/
noncomputable def sq (η : Fin 2 → ℂ) : ℝ := ‖η 0‖ ^ 2 + ‖η 1‖ ^ 2

/-- The Gaussian weight on `ℂ²`. -/
noncomputable def gauss (η : Fin 2 → ℂ) : ℝ := Real.exp (-sq η)

/-- The Hermitian product `conj η · ξ` of two vectors of `ℂ²`. -/
def pairing (η ξ : Fin 2 → ℂ) : ℂ := conj (η 0) * ξ 0 + conj (η 1) * ξ 1

/-- The monomial `η₀^k η₁^(N-k)`. -/
def monomial (N : ℕ) (k : Fin (N + 1)) (η : Fin 2 → ℂ) : ℂ := η 0 ^ (k : ℕ) * η 1 ^ (N - k)

/-- The inverse square norm of a monomial of degree `N`. -/
noncomputable def monomialCoeff (N : ℕ) (k : Fin (N + 1)) : ℂ :=
  ((π ^ 2 * (k : ℕ).factorial * (N - k).factorial : ℝ) : ℂ)⁻¹

/-- The square of the norm is not negative. -/
theorem sq_nonneg (η : Fin 2 → ℂ) : 0 ≤ sq η := by unfold sq; positivity

/-- The square of the norm is positive off the origin. -/
theorem sq_pos {η : Fin 2 → ℂ} (h : η ≠ 0) : 0 < sq η := by
  by_contra h'
  have h0 := le_antisymm (not_lt.1 h') (sq_nonneg η)
  have h1 := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h0
  exact h (funext fun i => by fin_cases i <;> simp_all)

/-- The square of the norm is continuous. -/
theorem continuous_sq : Continuous sq := by unfold sq; fun_prop

/-- The weight is continuous. -/
theorem continuous_gauss : Continuous gauss := (continuous_sq.neg).rexp

/-- The weight is positive. -/
theorem gauss_pos (η : Fin 2 → ℂ) : 0 < gauss η := Real.exp_pos _

/-- The monomials are continuous. -/
theorem continuous_monomial (N : ℕ) (k : Fin (N + 1)) : Continuous (monomial N k) := by
  unfold monomial; fun_prop

/-- Gaussian moments on `ℂ`. -/
theorem integral_pow_mul_exp {t : ℝ} (ht : 0 < t) (a : ℕ) :
    ∫ z : ℂ, (‖z‖ ^ 2) ^ a * rexp (-t * ‖z‖ ^ 2) = π * a.factorial / t ^ (a + 1) := by
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2 * (a : ℝ)) one_le_two
    (by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]) ht
  have h2 : (2 * (a : ℝ) + 2) / 2 = (a : ℝ) + 1 := by ring
  rw [neg_div, h2, Real.Gamma_nat_eq_factorial, Real.rpow_neg ht.le] at h
  rw [show ((a : ℝ) + 1) = ((a + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h
  convert h using 1
  · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast ‖z‖ 2]
    push_cast
    ring_nf
  · field_simp

/-- The integrand of a Gaussian moment on `ℂ` is integrable. -/
theorem integrable_pow_mul_exp {t : ℝ} (ht : 0 < t) (a : ℕ) :
    Integrable fun z : ℂ => (‖z‖ ^ 2) ^ a * rexp (-t * ‖z‖ ^ 2) := by
  by_contra h
  have := integral_undef h
  rw [integral_pow_mul_exp ht] at this
  exact absurd this (ne_of_gt (by positivity))

/-- Gaussian moments on `ℂ²`. -/
theorem integral_monomial_exp {t : ℝ} (ht : 0 < t) (a b : ℕ) :
    ∫ η : Fin 2 → ℂ, (‖η 0‖ ^ 2) ^ a * (‖η 1‖ ^ 2) ^ b * rexp (-t * sq η) =
      π ^ 2 * a.factorial * b.factorial / t ^ (a + b + 2) := by
  have h := integral_fintype_prod_volume_eq_prod (ι := Fin 2) (E := fun _ => ℂ)
    ![fun z : ℂ => (‖z‖ ^ 2) ^ a * rexp (-t * ‖z‖ ^ 2),
      fun z : ℂ => (‖z‖ ^ 2) ^ b * rexp (-t * ‖z‖ ^ 2)]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    integral_pow_mul_exp ht] at h
  convert h using 1
  · refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    simp only [sq]
    rw [mul_add, Real.exp_add]
    ring
  · field_simp
    ring

/-- The square norms of the monomials. -/
theorem integral_monomial (a b : ℕ) :
    ∫ η : Fin 2 → ℂ, gauss η * ((‖η 0‖ ^ 2) ^ a * (‖η 1‖ ^ 2) ^ b) =
      π ^ 2 * a.factorial * b.factorial := by
  have h := integral_monomial_exp one_pos a b
  simp only [one_pow, div_one, neg_mul, one_mul] at h
  rw [← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun η => by simp [gauss, mul_comm])

/-- The monomial moments are integrable. -/
theorem integrable_monomial_exp {t : ℝ} (ht : 0 < t) (a b : ℕ) :
    Integrable fun η : Fin 2 → ℂ => (‖η 0‖ ^ 2) ^ a * (‖η 1‖ ^ 2) ^ b * rexp (-t * sq η) := by
  by_contra h
  have := integral_undef h
  rw [integral_monomial_exp ht] at this
  exact absurd this (ne_of_gt (by positivity))

/-- The powers of the square of the norm expand in monomials. -/
theorem sq_pow (n : ℕ) (η : Fin 2 → ℂ) :
    sq η ^ n = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * ((‖η 0‖ ^ 2) ^ k * (‖η 1‖ ^ 2) ^ (n - k)) := by
  rw [sq, add_pow]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The powers of the square of the norm are integrable against a Gaussian. -/
theorem integrable_sq_pow_exp {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Integrable fun η : Fin 2 → ℂ => sq η ^ n * rexp (-t * sq η) := by
  simp only [sq_pow, Finset.sum_mul, mul_assoc]
  refine integrable_finsetSum _ fun k _ => Integrable.const_mul ?_ _
  simpa only [mul_assoc] using integrable_monomial_exp ht k (n - k)

/-- The moments of the square of the norm. -/
theorem integral_gauss_sq_pow (n : ℕ) :
    ∫ η : Fin 2 → ℂ, gauss η * sq η ^ n = π ^ 2 * (n + 1).factorial := by
  have hint : ∀ k, Integrable fun η : Fin 2 → ℂ =>
      (n.choose k : ℝ) * (gauss η * ((‖η 0‖ ^ 2) ^ k * (‖η 1‖ ^ 2) ^ (n - k))) := fun k => by
    refine ((integrable_monomial_exp one_pos k (n - k)).congr ?_).const_mul _
    exact Filter.Eventually.of_forall fun η => by simp [gauss, mul_comm]
  have hexp : ∀ η, gauss η * sq η ^ n = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (gauss η * ((‖η 0‖ ^ 2) ^ k * (‖η 1‖ ^ 2) ^ (n - k))) := fun η => by
    rw [sq_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [hexp]
  rw [integral_finsetSum _ fun k _ => hint k]
  simp only [integral_const_mul, integral_monomial]
  have : ∀ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (π ^ 2 * k.factorial * (n - k).factorial) = π ^ 2 * n.factorial := by
    intro k hk
    rw [← Nat.choose_mul_factorial_mul_factorial (Finset.mem_range_succ_iff.1 hk)]
    push_cast
    ring
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, Nat.factorial_succ]
  push_cast [nsmul_eq_mul]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A function that is continuous off the origin is measurable. -/
theorem aestronglyMeasurable_of_continuousOn {f : (Fin 2 → ℂ) → E}
    (hf : ContinuousOn f {0}ᶜ) : AEStronglyMeasurable f volume := by
  rw [← Measure.restrict_univ (μ := (volume : Measure (Fin 2 → ℂ))),
    ← Measure.restrict_congr_set (s := ({0}ᶜ : Set (Fin 2 → ℂ))) (t := Set.univ)]
  · exact hf.aestronglyMeasurable (measurableSet_singleton 0).compl
  · rw [ae_eq_univ, compl_compl, measure_singleton]

/-- A function of polynomial growth that is continuous off the origin is integrable against the
Gaussian. -/
theorem integrable_gauss_smul {f : (Fin 2 → ℂ) → E} (hf : ContinuousOn f {0}ᶜ) (C : ℝ) (n : ℕ)
    (hC : ∀ η, η ≠ 0 → ‖f η‖ ≤ C * sq η ^ n) :
    Integrable fun η => gauss η • f η := by
  refine Integrable.mono' ((integrable_sq_pow_exp one_pos n).const_mul C)
    (continuous_gauss.aestronglyMeasurable.smul (aestronglyMeasurable_of_continuousOn hf)) ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (0 : Fin 2 → ℂ))] with η hη
  rw [norm_smul, Real.norm_of_nonneg (gauss_pos η).le]
  calc gauss η * ‖f η‖ ≤ gauss η * (C * sq η ^ n) :=
        mul_le_mul_of_nonneg_left (hC η hη) (gauss_pos η).le
    _ = C * (sq η ^ n * rexp (-1 * sq η)) := by simp [gauss]; ring

/-- A complex linear map of `ℂ²` with determinant of absolute value one keeps the integrals. -/
theorem integral_comp_mulVec (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : ‖M.det‖ = 1)
    (f : (Fin 2 → ℂ) → E) : ∫ η, f (M.mulVec η) = ∫ η, f η := by
  set L : (Fin 2 → ℂ) →ₗ[ℝ] (Fin 2 → ℂ) := (Matrix.toLin' M).restrictScalars ℝ
  have hdet : LinearMap.det L = 1 := by
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply,
      Complex.normSq_eq_norm_sq, hM, one_pow]
  have hpres : Measure.map L volume = volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hdet]; exact one_ne_zero),
      hdet]
    simp
  let e : (Fin 2 → ℂ) ≃ₗ[ℝ] (Fin 2 → ℂ) :=
    LinearMap.equivOfDetNeZero L (by rw [hdet]; exact one_ne_zero)
  have := integral_map_equiv e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv f
    (μ := volume)
  rw [show (⇑e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv : _ → _) = L from rfl,
    hpres] at this
  exact this.symm

/-- The matrix of the rotation of `ℂ²` that takes the first basis vector to a unit vector. -/
def rotationTo (ξ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ξ 0, -conj (ξ 1); ξ 1, conj (ξ 0)]

/-- The rotation to a unit vector has determinant one. -/
theorem det_rotationTo {ξ : Fin 2 → ℂ} (hξ : sq ξ = 1) : (rotationTo ξ).det = 1 := by
  rw [rotationTo, Matrix.det_fin_two_of]
  have : ((sq ξ : ℝ) : ℂ) = 1 := by rw [hξ, Complex.ofReal_one]
  rw [sq] at this
  push_cast [← Complex.mul_conj'] at this
  linear_combination this

/-- The rotation to a unit vector keeps the norm. -/
theorem sq_rotationTo {ξ : Fin 2 → ℂ} (hξ : sq ξ = 1) (η : Fin 2 → ℂ) :
    sq ((rotationTo ξ).mulVec η) = sq η := by
  apply Complex.ofReal_injective
  have h1 : ((sq ξ : ℝ) : ℂ) = 1 := by rw [hξ, Complex.ofReal_one]
  rw [sq] at h1
  simp only [sq, rotationTo, Matrix.mulVec, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.of_apply, dotProduct, Fin.sum_univ_two]
  push_cast [← Complex.mul_conj'] at h1 ⊢
  simp only [map_add, map_mul, map_neg, Complex.conj_conj]
  linear_combination (η 0 * conj (η 0) + η 1 * conj (η 1)) * h1

/-- The pairing with the unit vector becomes the first coordinate after the rotation. -/
theorem pairing_rotationTo {ξ : Fin 2 → ℂ} (hξ : sq ξ = 1) (η : Fin 2 → ℂ) :
    pairing ((rotationTo ξ).mulVec η) ξ = conj (η 0) := by
  have h1 : ((sq ξ : ℝ) : ℂ) = 1 := by rw [hξ, Complex.ofReal_one]
  rw [sq] at h1
  simp only [pairing, rotationTo, Matrix.mulVec, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.of_apply, dotProduct, Fin.sum_univ_two]
  push_cast [← Complex.mul_conj'] at h1
  simp only [map_add, map_mul, map_neg, Complex.conj_conj]
  linear_combination conj (η 0) * h1

/-- A monomial moment with a weight that is invariant under the rotations of each coordinate
vanishes off the diagonal. -/
theorem integral_monomial_eq_zero (w : (Fin 2 → ℂ) → ℝ)
    (hw : ∀ (z : Fin 2 → ℂ) (η : Fin 2 → ℂ), (∀ i, ‖z i‖ = 1) → w (z * η) = w η)
    (a b c d : ℕ) (h : a ≠ c ∨ b ≠ d) :
    ∫ η : Fin 2 → ℂ, (w η : ℂ) * (η 0 ^ a * η 1 ^ b * conj (η 0 ^ c * η 1 ^ d)) = 0 := by
  have key : ∀ m n : ℕ, m ≠ n →
      ∃ z : ℂ, ‖z‖ = 1 ∧ z ^ m * conj z ^ n ≠ 1 := by
    intro m n hmn
    refine ⟨Complex.exp ((π / ((m : ℝ) - n) : ℝ) * Complex.I),
      Complex.norm_exp_ofReal_mul_I _, ?_⟩
    have hne : ((m : ℂ) - n) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hmn)
    rw [← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
      map_mul, Complex.conj_ofReal, Complex.conj_I,
      show (m : ℂ) * (((π / ((m : ℝ) - n) : ℝ) : ℂ) * Complex.I) +
        (n : ℂ) * (((π / ((m : ℝ) - n) : ℝ) : ℂ) * -Complex.I) = (π : ℂ) * Complex.I by
        push_cast; field_simp; ring, Complex.exp_pi_mul_I]
    norm_num
  obtain ⟨z, hz, hne⟩ : ∃ z : Fin 2 → ℂ, (∀ i, ‖z i‖ = 1) ∧
      z 0 ^ a * conj (z 0) ^ c * (z 1 ^ b * conj (z 1) ^ d) ≠ 1 := by
    rcases h with h | h
    · obtain ⟨x, hx, hx'⟩ := key a c h
      exact ⟨![x, 1], fun i => by fin_cases i <;> simp [hx], by simpa using hx'⟩
    · obtain ⟨x, hx, hx'⟩ := key b d h
      exact ⟨![1, x], fun i => by fin_cases i <;> simp [hx], by simpa using hx'⟩
  set f : (Fin 2 → ℂ) → ℂ := fun η =>
    (w η : ℂ) * (η 0 ^ a * η 1 ^ b * conj (η 0 ^ c * η 1 ^ d))
  have h1 := integral_comp_mulVec (Matrix.diagonal z)
    (by rw [Matrix.det_diagonal, Fin.prod_univ_two, norm_mul, hz, hz, one_mul]) f
  have h2 : ∀ η, f ((Matrix.diagonal z).mulVec η) =
      (z 0 ^ a * conj (z 0) ^ c * (z 1 ^ b * conj (z 1) ^ d)) * f η := fun η => by
    have he : (Matrix.diagonal z).mulVec η = z * η := funext fun i => Matrix.mulVec_diagonal z η i
    simp only [f, he, hw z η hz, Pi.mul_apply, mul_pow, map_mul, map_pow]
    ring
  simp only [h2, integral_const_mul] at h1
  have h3 : (z 0 ^ a * conj (z 0) ^ c * (z 1 ^ b * conj (z 1) ^ d) - 1) * ∫ η, f η = 0 := by
    rw [sub_mul, h1, one_mul, sub_self]
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne)

/-- The moments with a factor `|η|⁻²`: the inverse of `|η|²` averages to `1 / (n + 2)` in
degree `n`. -/
theorem integral_monomial_div_sq (a b : ℕ) (h : 0 < a + b) :
    ∫ η : Fin 2 → ℂ, gauss η * ((‖η 0‖ ^ 2) ^ a * (‖η 1‖ ^ 2) ^ b / sq η) =
      π ^ 2 * a.factorial * b.factorial / (a + b + 1) := by
  obtain ⟨n, hn⟩ : ∃ n, a + b = n + 1 := ⟨a + b - 1, by omega⟩
  set g : (Fin 2 → ℂ) → ℝ := fun η => (‖η 0‖ ^ 2) ^ a * (‖η 1‖ ^ 2) ^ b / sq η with hg
  set I : ℝ := ∫ η : Fin 2 → ℂ, gauss η * g η
  have hcont : ContinuousOn g {0}ᶜ :=
    (Continuous.continuousOn (by fun_prop)).div continuous_sq.continuousOn fun η hη =>
      (sq_pos hη).ne'
  have hbound : ∀ η, η ≠ 0 → ‖g η‖ ≤ sq η ^ n := fun η hη => by
    have h0 : ‖η 0‖ ^ 2 ≤ sq η := le_add_of_nonneg_right (by positivity)
    have h1 : ‖η 1‖ ^ 2 ≤ sq η := le_add_of_nonneg_left (by positivity)
    rw [Real.norm_of_nonneg (div_nonneg (by positivity) (sq_nonneg η)),
      div_le_iff₀ (sq_pos hη), ← pow_succ, ← hn, pow_add]
    gcongr
    exact pow_nonneg (sq_nonneg η) a
  have hint : ∀ t : ℝ, 0 < t → Integrable fun η => g η * rexp (-t * sq η) := fun t ht => by
    refine Integrable.mono' (integrable_sq_pow_exp ht n)
      ((aestronglyMeasurable_of_continuousOn hcont).mul
        (continuous_sq.const_mul _).rexp.aestronglyMeasurable) ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (0 : Fin 2 → ℂ))]
      with η hη
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (hbound η hη) (Real.exp_pos _).le
  -- scaling
  have hF : ∀ t : ℝ, 0 < t → ∫ η, g η * rexp (-t * sq η) = I / t ^ (n + 2) := by
    intro t ht
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    have h4 : Real.sqrt t ^ 4 = t ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, hsq]
    have hs : ∀ η : Fin 2 → ℂ, sq (Real.sqrt t • η) = t * sq η := fun η => by
      simp only [sq, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hsq, mul_add]
    have hgs : ∀ η : Fin 2 → ℂ, gauss (Real.sqrt t • η) * g (Real.sqrt t • η) =
        t ^ n * (g η * rexp (-t * sq η)) := fun η => by
      by_cases hη : η = 0
      · simp [hg, hη, sq]
      · simp only [hg, gauss, hs, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
          hsq]
        have := (sq_pos hη).ne'
        have hab : t ^ a * t ^ b = t ^ n * t := by rw [← pow_add, hn, pow_succ]
        field_simp
        linear_combination (((‖η 0‖ ^ 2) ^ a) * (‖η 1‖ ^ 2) ^ b) * hab
    have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin 2 → ℂ))
      (fun η => gauss η * g η) (Real.sqrt t) (hR := Real.sqrt_nonneg t)
    simp only [hgs, integral_const_mul, smul_eq_mul, Module.finrank_pi_fintype,
      Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
    norm_num [h4] at h
    rw [eq_div_iff (by positivity)]
    field_simp at h
    simp only [neg_mul]
    linear_combination h
  -- comparison with a difference quotient
  set J : ℝ := ∫ η : Fin 2 → ℂ, gauss η * ((‖η 0‖ ^ 2) ^ a * (‖η 1‖ ^ 2) ^ b)
  have hsqg : ∀ η, g η * sq η = (‖η 0‖ ^ 2) ^ a * (‖η 1‖ ^ 2) ^ b := fun η => by
    by_cases hη : η = 0
    · rcases Nat.eq_zero_or_pos a with ha | ha
      · simp [hg, hη, sq, zero_pow (show b ≠ 0 by omega)]
      · simp [hg, hη, sq, zero_pow ha.ne']
    · exact div_mul_cancel₀ _ (sq_pos hη).ne'
  have hg0 : ∀ η, 0 ≤ g η := fun η => div_nonneg (by positivity) (sq_nonneg η)
  have hJint : Integrable fun η : Fin 2 → ℂ => gauss η * ((‖η 0‖ ^ 2) ^ a * (‖η 1‖ ^ 2) ^ b) :=
    (integrable_monomial_exp one_pos a b).congr
      (Filter.Eventually.of_forall fun η => by simp [gauss, mul_comm])
  have hI1 : ∫ η, g η * rexp (-1 * sq η) = I :=
    integral_congr_ae (Filter.Eventually.of_forall fun η => by simp [gauss, mul_comm])
  have hlow : ∀ s : ℝ, 0 < s → (I - I / (1 + s) ^ (n + 2)) / s ≤ J := fun s hs => by
    rw [div_le_iff₀ hs, ← hF (1 + s) (by linarith), ← hI1,
      ← integral_sub (hint 1 one_pos) (hint (1 + s) (by linarith)), ← integral_mul_const]
    refine integral_mono ((hint 1 one_pos).sub (hint _ (by linarith))) (hJint.mul_const s)
      fun η => ?_
    have he : rexp (-(1 + s) * sq η) = gauss η * rexp (-(s * sq η)) := by
      rw [gauss, ← Real.exp_add]; ring_nf
    have h1 := Real.add_one_le_exp (-(s * sq η))
    simp only [he, show rexp (-1 * sq η) = gauss η by simp [gauss], ← hsqg η]
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hg0 η) (gauss_pos η).le)
    linear_combination this
  have hhigh : ∀ s : ℝ, 0 < s → s < 1 → J ≤ (I / (1 - s) ^ (n + 2) - I) / s := fun s hs hs1 => by
    rw [le_div_iff₀ hs, ← hF (1 - s) (by linarith), ← hI1,
      ← integral_sub (hint (1 - s) (by linarith)) (hint 1 one_pos), ← integral_mul_const]
    refine integral_mono (hJint.mul_const s) ((hint _ (by linarith)).sub (hint 1 one_pos))
      fun η => ?_
    have he : rexp (-(1 - s) * sq η) = gauss η * rexp (s * sq η) := by
      rw [gauss, ← Real.exp_add]; ring_nf
    have h1 := Real.add_one_le_exp (s * sq η)
    simp only [he, show rexp (-1 * sq η) = gauss η by simp [gauss], ← hsqg η]
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hg0 η) (gauss_pos η).le)
    linear_combination this
  have hd : HasDerivAt (fun s : ℝ => -(I / (1 + s) ^ (n + 2))) ((n + 2 : ℕ) * I) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => ((1 + s) ^ (n + 2))) ((n + 2 : ℕ) : ℝ) 0 := by
      exact (((hasDerivAt_id (0 : ℝ)).const_add 1).pow (n + 2)).congr_deriv (by simp)
    exact (((hasDerivAt_const (0 : ℝ) I).div h1 (by simp)).neg).congr_deriv (by simp [mul_comm])
  have hIJ : I * (n + 2) = J := by
    have htend := hd.tendsto_slope_zero
    apply le_antisymm
    · refine le_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun s : ℝ => (I - I / (1 + s) ^ (n + 2)) / s)
        ?_ (eventually_mem_nhdsWithin.mono fun s hs => hlow s hs)
      have := htend.mono_left (nhdsGT_le_nhdsNE _)
      push_cast at this
      rw [mul_comm]
      refine this.congr fun s => ?_
      simp only [zero_add, smul_eq_mul, add_zero, one_pow, div_one]
      ring
    · refine ge_of_tendsto (x := 𝓝[<] (0 : ℝ)) (f := fun s : ℝ => (I - I / (1 + s) ^ (n + 2)) / s)
        ?_ ?_
      · have := htend.mono_left (nhdsLT_le_nhdsNE _)
        push_cast at this
        rw [mul_comm]
        refine this.congr fun s => ?_
        simp only [zero_add, smul_eq_mul, add_zero, one_pow, div_one]
        ring
      · filter_upwards [eventually_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num))] with s hs hs'
        rw [Set.mem_Iio] at hs
        rw [Set.mem_Ioi] at hs'
        have := hhigh (-s) (by linarith) (by linarith)
        rw [sub_neg_eq_add] at this
        refine this.trans (le_of_eq ?_)
        field_simp
        ring
  have hJ : J = π ^ 2 * a.factorial * b.factorial := integral_monomial a b
  show I = _
  rw [eq_div_iff (by positivity), ← hJ, ← hIJ,
    show (a : ℝ) + b + 1 = (n : ℝ) + 2 by rw [← Nat.cast_add, hn]; push_cast; ring]

/-- The kernel bound in even degree. -/
theorem integral_kernel_le (M : ℕ) {ξ : Fin 2 → ℂ} (hξ : sq ξ = 1) :
    ∫ η : Fin 2 → ℂ, gauss η * ((‖pairing η ξ‖ ^ 2) ^ M * sq η ^ M) ≤
      2 * π ^ 2 * (2 * M).factorial := by
  rw [← integral_comp_mulVec (rotationTo ξ) (by rw [det_rotationTo hξ, norm_one])]
  simp only [gauss, sq_rotationTo hξ, pairing_rotationTo hξ, Complex.norm_conj]
  have hint : ∀ k, Integrable fun η : Fin 2 → ℂ => (M.choose k : ℝ) *
      (gauss η * ((‖η 0‖ ^ 2) ^ (M + k) * (‖η 1‖ ^ 2) ^ (M - k))) := fun k => by
    refine ((integrable_monomial_exp one_pos (M + k) (M - k)).congr ?_).const_mul _
    exact Filter.Eventually.of_forall fun η => by simp [gauss, mul_comm]
  have hexp : ∀ η : Fin 2 → ℂ, rexp (-sq η) * ((‖η 0‖ ^ 2) ^ M * sq η ^ M) =
      ∑ k ∈ Finset.range (M + 1), (M.choose k : ℝ) *
        (gauss η * ((‖η 0‖ ^ 2) ^ (M + k) * (‖η 1‖ ^ 2) ^ (M - k))) := fun η => by
    rw [sq_pow, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [gauss, pow_add]; ring
  simp only [hexp]
  rw [integral_finsetSum _ fun k _ => hint k]
  simp only [integral_const_mul, integral_monomial]
  -- the terms decrease geometrically
  have hterm : ∀ j, j ≤ M → (M.choose (M - j) : ℝ) * ((2 * M - j).factorial * j.factorial) ≤
      (2 * M).factorial * (1 / 2) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      rw [Nat.choose_symm (by omega)] at ih ⊢
      have h1 : (M.choose (j + 1) : ℝ) * (j + 1) = M.choose j * ((M : ℝ) - j) := by
        rw [← Nat.cast_sub (by omega : j ≤ M)]
        exact_mod_cast Nat.choose_succ_right_eq M j
      have h2 : ((2 * M - j).factorial : ℝ) = (2 * M - j) * (2 * M - (j + 1)).factorial := by
        rw [show 2 * M - j = (2 * M - (j + 1)) + 1 by omega, Nat.factorial_succ]
        push_cast [Nat.cast_sub (show j + 1 ≤ 2 * M by omega)]
        ring
      have hMj : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
      rw [h2] at ih
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      have hpos : 0 ≤ (M.choose j : ℝ) * ((2 * M - (j + 1)).factorial * j.factorial) := by
        positivity
      have key : (M.choose (j + 1) : ℝ) *
          ((2 * M - (j + 1)).factorial * ((j + 1) * j.factorial)) =
          ((M : ℝ) - j) * (M.choose j * ((2 * M - (j + 1)).factorial * j.factorial)) := by
        linear_combination ((2 * M - (j + 1)).factorial : ℝ) * (j.factorial : ℝ) * h1
      rw [key]
      nlinarith
  calc ∑ k ∈ Finset.range (M + 1), (M.choose k : ℝ) *
        (π ^ 2 * (M + k).factorial * (M - k).factorial)
      = π ^ 2 * ∑ j ∈ Finset.range (M + 1),
          (M.choose (M - j) : ℝ) * ((2 * M - j).factorial * j.factorial) := by
        rw [← Finset.sum_range_reflect, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range_succ_iff.1 hj
        rw [show M + 1 - 1 - j = M - j by omega, show M + (M - j) = 2 * M - j by omega,
          show M - (M - j) = j by omega]
        ring
    _ ≤ π ^ 2 * ∑ j ∈ Finset.range (M + 1), ((2 * M).factorial : ℝ) * (1 / 2 : ℝ) ^ j :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j hj => hterm j (Finset.mem_range_succ_iff.1 hj)) (by positivity)
    _ = π ^ 2 * (2 * M).factorial * ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ j := by
        rw [← Finset.mul_sum]; ring
    _ ≤ π ^ 2 * (2 * M).factorial * 2 := by
        gcongr
        exact sum_geometric_two_le _
    _ = 2 * π ^ 2 * (2 * M).factorial := by ring

end KTheory.Bergman
