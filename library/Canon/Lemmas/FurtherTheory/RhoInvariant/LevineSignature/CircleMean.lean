/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalFour.InfiniteRank.Base.CircleEval
import Canon.Lemmas.TopologicalFour.LTwoSignature.MatrixSignature
import Canon.LinearAlgebra.Matrix.HermitianSignature
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Real.Sign

/-!
# The `L²`-signature over the integers is a mean over the circle

A hermitian matrix over the group algebra of the infinite cyclic group has a hermitian value at
every point of the circle.  Its `L²`-signature is the mean of the signatures of these values: the
spectral measure integrates a polynomial to the mean of its sum over the eigenvalues, and the sign
is a bounded limit of polynomials.

## Main results

* `FurtherTheory.RhoInvariant.isL2Signature_circle`: the mean value.
-/

open MeasureTheory Set Filter Polynomial TopologicalFour.InfiniteRank
open scoped Topology Real ComplexConjugate

noncomputable section

namespace FurtherTheory.RhoInvariant

variable {n : ℕ}

/-- The traces of the powers of a hermitian matrix are the power sums of its eigenvalues. -/
theorem trace_pow_eq_sum_eigenvalues {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.IsHermitian) (m : ℕ) :
    (B ^ m).trace = ∑ i, (hB.eigenvalues i : ℂ) ^ m := by
  conv_lhs => rw [hB.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_pow,
    Matrix.trace_diagonal]
  simp

/-- The signature of a hermitian matrix is the sum of the signs of its eigenvalues. -/
theorem hermitianSignature_eq_sum_sign {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.IsHermitian) :
    (B.hermitianSignature : ℝ) = ∑ i, Real.sign (hB.eigenvalues i) := by
  have h : B.hermitianSignature = ((Finset.univ.filter fun i => 0 < hB.eigenvalues i).card : ℤ) -
      (Finset.univ.filter fun i => hB.eigenvalues i < 0).card := by
    simp only [Matrix.hermitianSignature, hB.roots_charpoly_eq_eigenvalues, Multiset.filter_map,
      Multiset.card_map, Function.comp_def]
    rfl
  rw [h]
  push_cast [Finset.card_filter]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (hB.eigenvalues i) 0 with hi | hi | hi
  · simp [hi, hi.le, Real.sign_of_neg hi]
  · simp [hi]
  · simp [hi, hi.le, Real.sign_of_pos hi]

/-- On a bounded interval the sign is the limit of bounded polynomials. -/
theorem exists_polynomials_tendsto_sign (T : ℝ) : ∃ p : ℕ → ℝ[X],
    (∀ k, ∀ x ∈ Icc (-T) T, |(p k).eval x| ≤ 2) ∧
      ∀ x ∈ Icc (-T) T, Tendsto (fun k => (p k).eval x) atTop (𝓝 (Real.sign x)) := by
  set f : ℕ → ℝ → ℝ := fun k x => max (-1) (min 1 (k * x))
  have hf : ∀ k, Continuous (f k) := fun k => by simp only [f]; fun_prop
  choose p hp using fun k : ℕ => exists_polynomial_near_of_continuousOn (-T) T (f k)
    (hf k).continuousOn (1 / (k + 1)) (by positivity)
  have hf1 : ∀ k x, |f k x| ≤ 1 := fun k x =>
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨p, fun k x hx => ?_, fun x hx => ?_⟩
  · have h1 : (1 : ℝ) / (k + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have := abs_sub_abs_le_abs_sub ((p k).eval x) (f k x)
    linarith [hp k x hx, hf1 k x]
  · have h0 : Tendsto (fun k : ℕ => (p k).eval x - f k x) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => (hp k x hx).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun k : ℕ => f k x) atTop (𝓝 (Real.sign x)) := by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / |x|)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      have hk' : 1 / |x| < k := hN.trans_le (by exact_mod_cast hk)
      rcases lt_trichotomy x 0 with h | h | h
      · rw [abs_of_neg h, div_lt_iff₀ (by linarith)] at hk'
        rw [Real.sign_of_neg h]
        exact (max_eq_left (by rw [min_le_iff]; right; linarith)).symm
      · simp [f, h]
      · rw [abs_of_pos h, div_lt_iff₀ h] at hk'
        rw [Real.sign_of_pos h]
        simp only [f]
        rw [min_eq_left hk'.le, max_eq_right (by norm_num)]
    simpa using h0.add h1

variable {A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ (Multiplicative ℤ))}

/-- On the circle the involution of the group algebra is complex conjugation. -/
theorem circleEval_adjointElement (θ : ℝ) (r : MonoidAlgebra ℂ (Multiplicative ℤ)) :
    circleEval θ (GroupRing.adjointElement r) = conj (circleEval θ r) := by
  have hadd : ∀ u v : MonoidAlgebra ℂ (Multiplicative ℤ), GroupRing.adjointElement (u + v) =
      GroupRing.adjointElement u + GroupRing.adjointElement v := fun u v =>
    Finsupp.sum_add_index' (fun _ => by simp) fun _ a b => by simp
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp [GroupRing.adjointElement]
  | add f g hf hg => rw [hadd, map_add, map_add, map_add, hf, hg]
  | single k c =>
    rw [show GroupRing.adjointElement (MonoidAlgebra.single k c) = .single k⁻¹ (conj c) by
      simp [GroupRing.adjointElement], circleEval_single, circleEval_single, map_mul,
      ← Complex.exp_conj]
    simp

/-- The values of a hermitian matrix on the circle are hermitian. -/
theorem isHermitian_map_circleEval (hA : ∀ i j, A i j = GroupRing.adjointElement (A j i)) (θ : ℝ) :
    (A.map (circleEval θ)).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by
    rw [Matrix.map_apply, Matrix.map_apply, Complex.star_def, ← circleEval_adjointElement, ← hA]

/-- **The `L²`-signature over the integers is a mean.**  It is the mean over the circle of the
signature of the value of the matrix. -/
theorem isL2Signature_circle (hA : ∀ i j, A i j = GroupRing.adjointElement (A j i)) :
    GroupRing.IsL2Signature A
      ((∫ θ in -π..π, ((A.map (circleEval θ)).hermitianSignature : ℝ)) / (2 * π)) := by
  obtain ⟨s, hs⟩ := TopologicalFour.LTwo.exists_isL2Signature hA
  obtain ⟨-, μ, hμ, ⟨R, hR⟩, hmom, hsμ⟩ := id hs
  set lam : ℝ → Fin n → ℝ := fun θ i => (isHermitian_map_circleEval hA θ).eigenvalues i
  -- power sums of the eigenvalues are values of the traces
  have hpow : ∀ m θ, ((∑ i, lam θ i ^ m : ℝ) : ℂ) = circleEval θ (∑ i, (A ^ m) i i) := by
    intro m θ
    have h := trace_pow_eq_sum_eigenvalues (isHermitian_map_circleEval hA θ) m
    push_cast
    rw [← h, map_sum, show A.map (circleEval θ) = (circleEval θ).toRingHom.mapMatrix A from rfl,
      ← map_pow]
    rfl
  have hcont : ∀ m, Continuous fun θ => ∑ i, lam θ i ^ m := fun m => by
    have := Complex.continuous_re.comp (continuous_circleEval (∑ i, (A ^ m) i i))
    refine this.congr fun θ => ?_
    simp only [Function.comp_apply, ← hpow m θ, Complex.ofReal_re]
  have hmoment : ∀ m : ℕ, ∫ x, x ^ m ∂μ = (∫ θ in -π..π, ∑ i, lam θ i ^ m) / (2 * π) := by
    intro m
    refine Complex.ofReal_injective ?_
    rw [hmom, GroupRing.powerTrace, Complex.ofReal_div, ← intervalIntegral.integral_ofReal]
    simp only [hpow, integral_circleEval]
    rw [MonoidAlgebra.coeff_sum, Finset.sum_apply']
    push_cast
    field_simp
  -- the eigenvalues are bounded
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -π) (b := π)).bddAbove_image (hcont 2).continuousOn
  set T := max R (C + 1)
  have hlam : ∀ θ ∈ Icc (-π) π, ∀ i, lam θ i ∈ Icc (-T) T := fun θ hθ i => by
    have h1 : lam θ i ^ 2 ≤ C := (Finset.single_le_sum (f := fun i => lam θ i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (hC ⟨θ, hθ, rfl⟩)
    have h2 : |lam θ i| ≤ C + 1 := abs_le.2
      ⟨by nlinarith [sq_nonneg (lam θ i + 1)], by nlinarith [sq_nonneg (lam θ i - 1)]⟩
    exact mem_Icc.2 (abs_le.1 (h2.trans (le_max_right _ _)))
  have hμT : ∀ᵐ x ∂μ, x ∈ Icc (-T) T := mem_of_superset (mem_ae_iff.2 hR)
    (Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _))
  have hint : ∀ g : ℝ → ℝ, Continuous g → Integrable g μ := fun g hg => by
    rw [← Measure.restrict_eq_self_of_ae_mem hμT]
    exact hg.continuousOn.integrableOn_compact isCompact_Icc
  have hpoly : ∀ p : ℝ[X], ∫ x, p.eval x ∂μ =
      (∫ θ in -π..π, ∑ i, p.eval (lam θ i)) / (2 * π) := fun p => by
    simp only [eval_eq_sum_range]
    rw [integral_finsetSum _ fun i _ => hint _ (by fun_prop)]
    simp only [Finset.sum_comm (s := Finset.univ), ← Finset.mul_sum, integral_const_mul, hmoment]
    rw [intervalIntegral.integral_finsetSum fun i _ =>
      ((hcont i).const_mul _).intervalIntegrable _ _, Finset.sum_div]
    simp only [intervalIntegral.integral_const_mul, mul_div_assoc]
  have hpolyc : ∀ p : ℝ[X], Continuous fun θ => ∑ i, p.eval (lam θ i) := fun p => by
    simp only [eval_eq_sum_range, Finset.sum_comm (s := Finset.univ), ← Finset.mul_sum]
    exact continuous_finsetSum _ fun i _ => (hcont i).const_mul _
  obtain ⟨p, hp2, hp⟩ := exists_polynomials_tendsto_sign T
  have h1 : Tendsto (fun k => ∫ x, (p k).eval x ∂μ) atTop (𝓝 (∫ x, Real.sign x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 2)
      (fun k => (p k).continuous.aestronglyMeasurable) (integrable_const _)
      (fun k => hμT.mono fun x hx => hp2 k x hx) (hμT.mono fun x hx => hp x hx)
  have h2 : Tendsto (fun k => ∫ θ in -π..π, ∑ i, (p k).eval (lam θ i)) atTop
      (𝓝 (∫ θ in -π..π, ∑ i, Real.sign (lam θ i))) := by
    have hI : ∀ θ ∈ uIoc (-π) π, θ ∈ Icc (-π) π := fun θ hθ => by
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
      exact Ioc_subset_Icc_self hθ
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * n)
      (.of_forall fun k => (hpolyc (p k)).aestronglyMeasurable)
      (.of_forall fun k => .of_forall fun θ hθ => ?_) (by simp)
      (.of_forall fun θ hθ => tendsto_finsetSum _ fun i _ => hp _ (hlam θ (hI θ hθ) i))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 2 fun i _ =>
      hp2 k _ (hlam θ (hI θ hθ) i)).trans_eq ?_)
    simp [mul_comm]
  have hsign : ∫ x, Real.sign x ∂μ = s := by
    have e : ∀ x, Real.sign x = (Ioi (0 : ℝ)).indicator 1 x - (Iio (0 : ℝ)).indicator 1 x := by
      intro x
      rcases lt_trichotomy x 0 with h | h | h
      · simp [Real.sign_of_neg h, h, h.le]
      · simp [h]
      · simp [Real.sign_of_pos h, h, h.le]
    have h1 : Integrable (1 : ℝ → ℝ) μ := integrable_const 1
    simp only [e]
    rw [integral_sub (h1.indicator measurableSet_Ioi) (h1.indicator measurableSet_Iio),
      integral_indicator_one measurableSet_Ioi, integral_indicator_one measurableSet_Iio, hsμ]
    rfl
  have hmean : s = (∫ θ in -π..π, ((A.map (circleEval θ)).hermitianSignature : ℝ)) / (2 * π) := by
    rw [← hsign]
    refine tendsto_nhds_unique h1 ?_
    simp only [hpoly, hermitianSignature_eq_sum_sign (isHermitian_map_circleEval hA _)]
    exact h2.div_const _
  exact hmean ▸ hs

end FurtherTheory.RhoInvariant
