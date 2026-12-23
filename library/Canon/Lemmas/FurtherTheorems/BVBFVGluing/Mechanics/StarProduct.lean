/-
The star product of polynomials in positions and momenta.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.FurtherTheorems.BVBFVGluing.Mechanics

/-!
# The star product

The star product of polynomials in `q` and `p` is associative.  It is determined by the products
with the variables on the right.

## Main definitions

* `FurtherTheorems.BVBFVGluing.starTerm`: a term of the star product.
* `FurtherTheorems.BVBFVGluing.rightMomentum`: the star product with a momentum on the right.

## Main results

* `FurtherTheorems.BVBFVGluing.starProduct_mul_position`, `starProduct_mul_momentum`: products with
  variables.
* `FurtherTheorems.BVBFVGluing.starProduct_assoc`: the star product is associative.

This file contains lemmas and auxiliary definitions only.
-/

open MvPolynomial
open scoped TensorProduct

noncomputable section

namespace FurtherTheorems.BVBFVGluing

open BVBFV

variable {κ : Type} [Fintype κ]

/-- The term of order `m` of the star product, without its coefficient. -/
def starTerm (m : ℕ) : MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ) →ₗ[LaurentPolynomial ℂ]
    MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ) →ₗ[LaurentPolynomial ℂ]
      MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ) :=
  (TensorProduct.mk _ _ _).compr₂ (LinearMap.mul' (LaurentPolynomial ℂ) _ ∘ₗ
    (∑ i, TensorProduct.map (pderiv (Sum.inl i)).toLinearMap
      (pderiv (Sum.inr i)).toLinearMap) ^ m)

variable (f g h : MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ)) (m : ℕ) (i : κ)

theorem starTerm_zero : starTerm 0 f g = f * g := by
  simp [starTerm]

theorem starTerm_succ : starTerm (m + 1) f g =
    ∑ i, starTerm m (pderiv (Sum.inl i) f) (pderiv (Sum.inr i) g) := by
  simp [starTerm, pow_succ, LinearMap.sum_apply, map_sum]

/-- A derivative lowers the degree. -/
theorem totalDegree_pderiv_lt {σ R : Type*} [CommSemiring R] {f : MvPolynomial σ R} {s : σ}
    (h : pderiv s f ≠ 0) : (pderiv s f).totalDegree < f.totalDegree := by
  have hlt : ∀ a ∈ (pderiv s f).support, (a.sum fun _ e => e) < f.totalDegree := fun a ha => by
    rw [mem_support_iff, coeff_pderiv] at ha
    have h1 := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul ha))
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl] at h1
    omega
  obtain ⟨a, ha⟩ := support_nonempty.2 h
  exact (Finset.sup_lt_iff (Nat.zero_lt_of_lt (hlt a ha))).2 hlt

theorem totalDegree_pderiv_lt_succ {σ R : Type*} [CommSemiring R] (s : σ) (f : MvPolynomial σ R) :
    (pderiv s f).totalDegree < f.totalDegree + 1 := by
  by_cases h : pderiv s f = 0
  · rw [h, totalDegree_zero]
    exact Nat.succ_pos _
  · exact (totalDegree_pderiv_lt h).trans (Nat.lt_succ_self _)

/-- The terms of high order vanish. -/
theorem starTerm_eq_zero {f : MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ)} {m : ℕ}
    (h : f.totalDegree < m) : starTerm m f g = 0 := by
  induction m generalizing f g with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    rw [starTerm_succ]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h0 : pderiv (Sum.inl i) f = 0
    · rw [h0, map_zero, LinearMap.zero_apply]
    · exact ih _ ((totalDegree_pderiv_lt h0).trans_le (Nat.le_of_lt_succ h))

theorem starTerm_mul_position : starTerm m f (g * X (Sum.inl i)) =
    X (Sum.inl i) * starTerm m f g := by
  induction m generalizing f g with
  | zero => rw [starTerm_zero, starTerm_zero]; ring
  | succ m ih =>
    rw [starTerm_succ, starTerm_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pderiv_mul, pderiv_X_of_ne (by simp), mul_zero, add_zero, ih]

theorem starTerm_momentum_mul : starTerm m (X (Sum.inr i) * f) g =
    X (Sum.inr i) * starTerm m f g := by
  induction m generalizing f g with
  | zero => rw [starTerm_zero, starTerm_zero, mul_assoc]
  | succ m ih =>
    rw [starTerm_succ, starTerm_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pderiv_mul, pderiv_X_of_ne (by simp), zero_mul, zero_add, ih]

/-- Partial derivatives commute. -/
theorem pderiv_comm {σ R : Type*} [CommSemiring R] (s t : σ) (f : MvPolynomial σ R) :
    pderiv s (pderiv t f) = pderiv t (pderiv s f) := by
  by_cases h : s = t
  · rw [h]
  · ext a
    simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne h,
      Finsupp.single_eq_of_ne (Ne.symm h), add_zero, add_right_comm a]
    ring

theorem pderiv_starTerm (s : κ ⊕ κ) : pderiv s (starTerm m f g) =
    starTerm m (pderiv s f) g + starTerm m f (pderiv s g) := by
  induction m generalizing f g with
  | zero => rw [starTerm_zero, starTerm_zero, starTerm_zero, pderiv_mul]
  | succ m ih =>
    rw [starTerm_succ, starTerm_succ, starTerm_succ, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [ih, pderiv_comm s, pderiv_comm s]

theorem starTerm_mul_momentum : starTerm m f (g * X (Sum.inr i)) =
    X (Sum.inr i) * starTerm m f g + m • starTerm (m - 1) (pderiv (Sum.inl i) f) g := by
  classical
  induction m generalizing f g with
  | zero => rw [starTerm_zero, starTerm_zero]; simp; ring
  | succ m ih =>
    have h : ∀ j, pderiv (Sum.inr j) (g * X (Sum.inr i)) =
        pderiv (Sum.inr j) g * X (Sum.inr i) + if j = i then g else 0 := fun j => by
      rw [pderiv_mul, pderiv_X]
      by_cases hj : j = i <;> simp [hj]
    have h' : ∀ j, starTerm m (pderiv (Sum.inl j) f) (if j = i then g else 0) =
        if j = i then starTerm m (pderiv (Sum.inl i) f) g else 0 := fun j => by
      by_cases hj : j = i <;> simp [hj]
    rw [starTerm_succ, starTerm_succ]
    simp only [h, map_add, ih, h', Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [add_assoc]
    refine congrArg _ ?_
    rw [Nat.add_sub_cancel, add_smul, one_smul]
    refine congrArg (· + _) ?_
    rcases m with _ | m
    · simp
    · rw [← Finset.smul_sum, Nat.add_sub_cancel, starTerm_succ]
      simp only [pderiv_comm (Sum.inl i)]

/-- The coefficients of the star product are those of an exponential. -/
theorem succ_smul_starCoefficient :
    (m + 1) • hbarMonomial (Complex.I ^ (m + 1) / (m + 1).factorial) (m + 1 : ℕ) =
      hbarMonomial Complex.I 1 * hbarMonomial (Complex.I ^ m / m.factorial) m := by
  have h : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast m.succ_ne_zero
  have h' : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [hbarMonomial_mul, ← Nat.cast_smul_eq_nsmul ℂ, smul_hbarMonomial, Nat.factorial_succ]
  refine congrArg₂ hbarMonomial ?_ (by push_cast; ring)
  push_cast
  field_simp
  ring

/-- The star product as a sum of enough terms. -/
theorem starProduct_eq_sum {f : MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ)} {N : ℕ}
    (h : f.totalDegree < N) : starProduct f g = ∑ m ∈ Finset.range N,
      hbarMonomial (Complex.I ^ m / m.factorial) m • starTerm m f g := by
  refine Finset.sum_subset (Finset.range_subset_range.2 h) fun m _ hm => ?_
  rw [Finset.mem_range, not_lt] at hm
  exact (congrArg _ (starTerm_eq_zero g hm)).trans (smul_zero _)

theorem starProduct_add (g' : MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ)) :
    starProduct f (g + g') = starProduct f g + starProduct f g' := by
  rw [starProduct_eq_sum _ (Nat.lt_succ_self _), starProduct_eq_sum _ (Nat.lt_succ_self _),
    starProduct_eq_sum _ (Nat.lt_succ_self _), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by rw [map_add, smul_add]

theorem add_starProduct (f' : MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ)) :
    starProduct (f + f') g = starProduct f g + starProduct f' g := by
  have h : ∀ u ∈ ({f, f', f + f'} : Set (MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ))),
      u.totalDegree < f.totalDegree + f'.totalDegree + (f + f').totalDegree + 1 := by
    rintro u (rfl | rfl | rfl) <;> omega
  rw [starProduct_eq_sum _ (h f (by simp)), starProduct_eq_sum _ (h f' (by simp)),
    starProduct_eq_sum _ (h (f + f') (by simp)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by rw [map_add, LinearMap.add_apply, smul_add]

theorem starProduct_smul (r : LaurentPolynomial ℂ) :
    starProduct f (r • g) = r • starProduct f g := by
  rw [starProduct_eq_sum _ (Nat.lt_succ_self _), starProduct_eq_sum _ (Nat.lt_succ_self _),
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [map_smul, smul_comm]

theorem smul_starProduct (r : LaurentPolynomial ℂ) :
    starProduct (r • f) g = r • starProduct f g := by
  rw [starProduct_eq_sum _ ((totalDegree_smul_le r f).trans_lt (Nat.lt_succ_self _)),
    starProduct_eq_sum _ (Nat.lt_succ_self _), Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [map_smul, LinearMap.smul_apply, smul_comm]

theorem starProduct_C (r : LaurentPolynomial ℂ) : starProduct f (C r) = r • f := by
  rw [starProduct_eq_sum _ (Nat.lt_succ_self _), Finset.sum_range_succ']
  refine (add_eq_right.2 (Finset.sum_eq_zero fun m _ => ?_)).trans ?_
  · rw [starTerm_succ]
    simp
  · rw [starTerm_zero, mul_comm, C_mul']
    simp [hbarMonomial]

/-- The star product of a polynomial with a momentum on the right. -/
def rightMomentum : MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ) :=
  X (Sum.inr i) * f + hbarMonomial Complex.I 1 • pderiv (Sum.inl i) f

/-- **A position on the right** multiplies. -/
theorem starProduct_mul_position : starProduct f (g * X (Sum.inl i)) =
    starProduct f g * X (Sum.inl i) := by
  rw [starProduct_eq_sum _ (Nat.lt_succ_self _), starProduct_eq_sum _ (Nat.lt_succ_self _),
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ => by
    rw [starTerm_mul_position, mul_comm, smul_mul_assoc]

/-- A momentum on the left multiplies. -/
theorem starProduct_momentum_mul : starProduct (X (Sum.inr i) * f) g =
    X (Sum.inr i) * starProduct f g := by
  have h : (X (Sum.inr i) * f).totalDegree < f.totalDegree + 2 := by
    refine (totalDegree_mul _ _).trans_lt ?_
    rw [totalDegree_X]
    omega
  rw [starProduct_eq_sum _ h,
    starProduct_eq_sum _ (show f.totalDegree < f.totalDegree + 2 by omega), Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by
    rw [starTerm_momentum_mul, mul_smul_comm]

/-- **A momentum on the right** goes over to the other factor. -/
theorem starProduct_mul_momentum : starProduct f (g * X (Sum.inr i)) =
    starProduct (rightMomentum f i) g := by
  rw [rightMomentum, add_starProduct, starProduct_momentum_mul, smul_starProduct,
    starProduct_eq_sum _ (totalDegree_pderiv_lt_succ _ f),
    starProduct_eq_sum _ (show f.totalDegree < f.totalDegree + 1 + 1 by omega),
    starProduct_eq_sum _ (show f.totalDegree < f.totalDegree + 1 + 1 by omega), Finset.mul_sum,
    Finset.smul_sum]
  simp only [starTerm_mul_momentum, smul_add, Finset.sum_add_distrib, mul_smul_comm]
  refine congrArg _ ?_
  rw [Finset.sum_range_succ', zero_smul, smul_zero, add_zero]
  exact Finset.sum_congr rfl fun m _ => by
    rw [Nat.add_sub_cancel, smul_smul, ← succ_smul_starCoefficient, smul_comm, smul_assoc]

/-- The derivative by a variable is a derivation of the star product. -/
theorem pderiv_starProduct (s : κ ⊕ κ) : pderiv s (starProduct f g) =
    starProduct (pderiv s f) g + starProduct f (pderiv s g) := by
  rw [starProduct_eq_sum _ (totalDegree_pderiv_lt_succ s f),
    starProduct_eq_sum _ (Nat.lt_succ_self _), starProduct_eq_sum _ (Nat.lt_succ_self _), map_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by rw [Derivation.map_smul, pderiv_starTerm, smul_add]

theorem rightMomentum_starProduct : rightMomentum (starProduct f g) i =
    starProduct f (rightMomentum g i) := by
  rw [rightMomentum, rightMomentum, starProduct_add, mul_comm (X (Sum.inr i)) g,
    starProduct_mul_momentum, rightMomentum, add_starProduct, starProduct_momentum_mul,
    smul_starProduct, starProduct_smul, pderiv_starProduct, smul_add, add_assoc]

/-- **The star product is associative.** -/
theorem starProduct_assoc :
    starProduct (starProduct f g) h = starProduct f (starProduct g h) := by
  induction h using MvPolynomial.induction_on generalizing g with
  | C r => rw [starProduct_C, starProduct_C, starProduct_smul]
  | add h h' ih ih' => rw [starProduct_add, starProduct_add, starProduct_add, ih, ih']
  | mul_X h s ih =>
    rcases s with i | i
    · rw [starProduct_mul_position, starProduct_mul_position, starProduct_mul_position, ih]
    · rw [starProduct_mul_momentum, starProduct_mul_momentum, rightMomentum_starProduct, ih]

end FurtherTheorems.BVBFVGluing
