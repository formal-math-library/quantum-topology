/-
The formal Gaussian average of a polynomial is linear and satisfies Wick's recursion.
-/
import Canon.KnotResurgence.NeumannZagier
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Formal Gaussian averages

For a matrix `P` over a field, the formal Gaussian average of a polynomial `p` is the value at the
origin of `exp (L / 2) p`, with the operator `L = ∑ a b, P a b ∂_a ∂_b`.

## Main results

* `Published3.Links.FormalGaussian.gaussianAverage_add`,
  `Published3.Links.FormalGaussian.gaussianAverage_smul`: linearity.
* `Published3.Links.FormalGaussian.gaussianAverage_X_mul`: for a symmetric matrix `P` in
  characteristic zero, `⟨x_a p⟩ = ⟨∑ b, P a b ∂_b p⟩`.
-/

namespace Published3.Links.FormalGaussian

open MvPolynomial Finset

open scoped Nat

variable {ι R : Type*} [Fintype ι] [Field R] (P : Matrix ι ι R)

/-- The operator `L = ∑ a b, P a b ∂_a ∂_b` on polynomials. -/
noncomputable def contraction : Module.End R (MvPolynomial ι R) :=
  ∑ a, ∑ b, P a b • ((pderiv (R := R) a).toLinearMap * (pderiv (R := R) b).toLinearMap)

theorem contraction_apply (p : MvPolynomial ι R) :
    contraction P p = ∑ a, ∑ b, C (P a b) * pderiv a (pderiv b p) := by
  simp [contraction, LinearMap.sum_apply, C_mul']

/-- A power of `L` kills the homogeneous polynomials of smaller degree. -/
theorem contraction_pow_apply_of_isHomogeneous {n j : ℕ} (hj : n < j) {p : MvPolynomial ι R}
    (hp : p.IsHomogeneous n) : (contraction P ^ j) p = 0 := by
  induction j generalizing n p with
  | zero => omega
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply]
    have h : (contraction P p).IsHomogeneous (n - 1 - 1) := by
      rw [contraction_apply]
      refine IsHomogeneous.sum _ _ _ fun a _ => IsHomogeneous.sum _ _ _ fun b _ => ?_
      rw [← zero_add (n - 1 - 1)]
      exact (isHomogeneous_C _ _).mul hp.pderiv.pderiv
    rcases n with _ | n
    · have h0 : contraction P p = 0 := by
        rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
        rw [contraction_apply, hp]
        simp
      rw [h0, map_zero]
    · exact ih (by omega) h

/-- A power of `L` kills the polynomials of smaller degree. -/
theorem contraction_pow_apply_eq_zero {p : MvPolynomial ι R} {j : ℕ} (hj : p.totalDegree < j) :
    (contraction P ^ j) p = 0 := by
  rw [← sum_homogeneousComponent p, map_sum]
  refine sum_eq_zero fun n hn => contraction_pow_apply_of_isHomogeneous P ?_
    (homogeneousComponent_isHomogeneous n p)
  rw [mem_range] at hn
  omega

/-- The formal Gaussian average can be summed up to any bound above the degree. -/
theorem gaussianAverage_eq_sum {p : MvPolynomial ι R} {N : ℕ} (hN : p.totalDegree < N) :
    gaussianAverage P p = ∑ j ∈ range N,
      constantCoeff ((contraction P ^ j) p) / ((2 : R) ^ j * (j ! : R)) := by
  have h : (fun q => ∑ a, ∑ b, C (P a b) * pderiv a (pderiv b q)) = contraction P :=
    funext fun q => (contraction_apply P q).symm
  rw [gaussianAverage, h]
  refine (sum_subset (range_subset_range.2 hN) fun j _ hj => ?_).trans
    (sum_congr rfl fun j _ => ?_)
  · rw [mem_range, not_lt] at hj
    rw [← Module.End.coe_pow, contraction_pow_apply_eq_zero P hj, map_zero, zero_div]
  · rw [Module.End.coe_pow]

/-- The formal Gaussian average is additive. -/
theorem gaussianAverage_add (p q : MvPolynomial ι R) :
    gaussianAverage P (p + q) = gaussianAverage P p + gaussianAverage P q := by
  have h := totalDegree_add p q
  rw [gaussianAverage_eq_sum P (N := max p.totalDegree q.totalDegree + 1) (by omega),
    gaussianAverage_eq_sum P (N := max p.totalDegree q.totalDegree + 1)
      (Nat.lt_succ_of_le (le_max_left _ _)),
    gaussianAverage_eq_sum P (N := max p.totalDegree q.totalDegree + 1)
      (Nat.lt_succ_of_le (le_max_right _ _)), ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [map_add, map_add, add_div]

/-- The formal Gaussian average commutes with scalars. -/
theorem gaussianAverage_smul (c : R) (p : MvPolynomial ι R) :
    gaussianAverage P (c • p) = c * gaussianAverage P p := by
  rw [gaussianAverage_eq_sum P (Nat.lt_succ_of_le (totalDegree_smul_le c p)),
    gaussianAverage_eq_sum P p.totalDegree.lt_succ_self, mul_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul, constantCoeff_smul, smul_eq_mul, mul_div_assoc]

/-- The operator `∑ b, P a b ∂_b`. -/
noncomputable def shift (a : ι) : Module.End R (MvPolynomial ι R) :=
  ∑ b, P a b • (pderiv (R := R) b).toLinearMap

theorem shift_apply (a : ι) (p : MvPolynomial ι R) :
    shift P a p = ∑ b, P a b • pderiv b p := by
  simp [shift, LinearMap.sum_apply]

omit [Fintype ι] in
/-- Partial derivatives commute. -/
theorem commute_pderiv (a b : ι) :
    Commute (pderiv (R := R) a).toLinearMap (pderiv (R := R) b).toLinearMap := by
  classical
  have h : ⁅pderiv (R := R) a, pderiv (R := R) b⁆ = 0 := derivation_ext fun i => by
    rw [Derivation.commutator_apply, pderiv_X, pderiv_X, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  refine LinearMap.ext fun p => ?_
  have hp := DFunLike.congr_fun h p
  rw [Derivation.commutator_apply] at hp
  exact sub_eq_zero.mp hp

/-- The operators `L` and `∑ b, P a b ∂_b` commute. -/
theorem commute_contraction_shift (a : ι) : Commute (contraction P) (shift P a) :=
  Commute.sum_left _ _ _ fun c _ => Commute.sum_left _ _ _ fun d _ => Commute.sum_right _ _ _
    fun b _ => (((commute_pderiv c b).mul_left (commute_pderiv d b)).smul_left _).smul_right _

open Classical in
omit [Fintype ι] in
/-- `∂_b (x_a p) = x_a ∂_b p + δ_ab p`. -/
theorem pderiv_X_mul (a b : ι) (p : MvPolynomial ι R) :
    pderiv b (X a * p) = X a * pderiv b p + if b = a then p else 0 := by
  rw [pderiv_mul, pderiv_X, Pi.single_apply, add_comm]
  congr 1
  by_cases h : a = b
  · rw [if_pos h, if_pos h.symm, one_mul]
  · rw [if_neg h, if_neg (Ne.symm h), zero_mul]

/-- For a symmetric matrix `P`, `L (x_a p) = x_a L (p) + 2 ∑ b, P a b ∂_b p`. -/
theorem contraction_X_mul (hP : P.IsSymm) (a : ι) (p : MvPolynomial ι R) :
    contraction P (X a * p) = X a * contraction P p + (2 : R) • shift P a p := by
  classical
  have h : ∀ c d : ι, C (P c d) * pderiv c (pderiv d (X a * p)) =
      X a * (C (P c d) * pderiv c (pderiv d p)) +
        ((if c = a then P a d • pderiv d p else 0) + if d = a then P a c • pderiv c p else 0) := by
    intro c d
    rw [pderiv_X_mul, map_add, pderiv_X_mul, mul_add, mul_add, mul_left_comm, add_assoc]
    congr 2
    · split_ifs with hc
      · rw [hc, C_mul']
      · rw [mul_zero]
    · split_ifs with hd
      · rw [hd, C_mul', hP.apply]
      · rw [map_zero, mul_zero]
  rw [contraction_apply, contraction_apply, shift_apply]
  simp_rw [h, sum_add_distrib, ← mul_sum]
  simp [two_smul, sum_ite_eq']

/-- The commutator of a power of `L` with `x_a`. -/
theorem contraction_pow_X_mul (hP : P.IsSymm) (a : ι) (j : ℕ) (p : MvPolynomial ι R) :
    (contraction P ^ (j + 1)) (X a * p) = X a * (contraction P ^ (j + 1)) p +
      (2 * (j + 1) : R) • shift P a ((contraction P ^ j) p) := by
  induction j with
  | zero => simp [contraction_X_mul P hP]
  | succ j ih =>
    have h : contraction P (shift P a ((contraction P ^ j) p)) =
        shift P a ((contraction P ^ (j + 1)) p) := by
      have h1 := LinearMap.congr_fun (commute_contraction_shift P a).eq ((contraction P ^ j) p)
      rw [Module.End.mul_apply, Module.End.mul_apply] at h1
      rw [h1, pow_succ', Module.End.mul_apply]
    rw [pow_succ' _ (j + 1), Module.End.mul_apply, ih, map_add, contraction_X_mul P hP, map_smul, h,
      Module.End.mul_apply, add_assoc, ← add_smul]
    push_cast
    ring_nf

/-- **Wick's recursion**: for a symmetric matrix `P` in characteristic zero,
`⟨x_a p⟩ = ⟨∑ b, P a b ∂_b p⟩`. -/
theorem gaussianAverage_X_mul [CharZero R] (hP : P.IsSymm) (a : ι) (p : MvPolynomial ι R) :
    gaussianAverage P (X a * p) = gaussianAverage P (∑ b, P a b • pderiv b p) := by
  have h1 := totalDegree_mul (X a) p
  rw [totalDegree_X] at h1
  rw [← shift_apply, gaussianAverage_eq_sum P
    (N := max p.totalDegree (shift P a p).totalDegree + 1 + 1) (by omega),
    gaussianAverage_eq_sum P (N := max p.totalDegree (shift P a p).totalDegree + 1) (by omega),
    sum_range_succ', pow_zero, Module.End.one_apply, map_mul, constantCoeff_X, zero_mul, zero_div,
    add_zero]
  refine sum_congr rfl fun j _ => ?_
  have h := LinearMap.congr_fun ((commute_contraction_shift P a).pow_left j).eq p
  rw [Module.End.mul_apply, Module.End.mul_apply] at h
  have h2 : (2 : R) ≠ 0 := two_ne_zero
  have h3 : (j ! : R) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have h4 : (j : R) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
  rw [contraction_pow_X_mul P hP, map_add, map_mul, constantCoeff_X, zero_mul, zero_add,
    constantCoeff_smul, ← h, Nat.factorial_succ, smul_eq_mul]
  push_cast
  field_simp
  ring

end Published3.Links.FormalGaussian
