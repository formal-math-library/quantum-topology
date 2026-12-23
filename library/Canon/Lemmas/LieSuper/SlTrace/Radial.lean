/-
The radial part of the Laplacian on matrices and the orbit averages.
-/
import Canon.Lemmas.LieSuper.SlTrace.Kernel

/-!
# The radial part of the Laplacian

On an invariant polynomial the Laplacian of the trace form restricts to diagonal matrices as the
Laplacian conjugated by the Vandermonde product, and the derivative along the identity as the sum
of the derivatives. So the orbit kernels are eigenfunctions and a squared length under the orbit
average is a squared length of the weight.

## Main results

* `MatrixInvariant.vandermondeProd_mul_restrict_laplacian`
* `SlTrace.orbitPolynomial_sum_sq_mul`: the strut rule.
-/

noncomputable section

open Finset MvPolynomial SlTrace

namespace MatrixInvariant

variable {n : ℕ} {K : Type*} [CommRing K]

/-- The Laplacian of the trace form. -/
def laplacian (p : MvPolynomial (Fin n × Fin n) K) : MvPolynomial (Fin n × Fin n) K :=
  ∑ i, ∑ j, pderiv (i, j) (pderiv (j, i) p)

/-- The derivative along the identity matrix. -/
def traceDerivative (p : MvPolynomial (Fin n × Fin n) K) : MvPolynomial (Fin n × Fin n) K :=
  ∑ i, pderiv (i, i) p

/-- A partial derivative past a derivation of a bracket. -/
theorem pderiv_adDerivation (a b : Fin n) (v : Fin n × Fin n)
    (p : MvPolynomial (Fin n × Fin n) K) :
    pderiv v (adDerivation a b p) = adDerivation a b (pderiv v p) +
      ((if v.1 = b then pderiv (a, v.2) p else 0) - if v.2 = a then pderiv (v.1, b) p else 0) := by
  obtain ⟨i, j⟩ := v
  have hterm : ∀ u w : Fin n × Fin n, pderiv (i, j) (X u * pderiv w p) =
      X u * pderiv w (pderiv (i, j) p) + if (i, j) = u then pderiv w p else 0 := fun u w => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_comm (i, j) w, pderiv_X,
      Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp only [eq_comm]
  have h1 : (∑ d, if (i, j) = (b, d) then pderiv (a, d) p else 0) =
      if i = b then pderiv (a, j) p else 0 := by
    rcases eq_or_ne i b with h | h
    · simp [h]
    · simp [h]
  have h2 : (∑ d, if (i, j) = (d, a) then pderiv (d, b) p else 0) =
      if j = a then pderiv (i, b) p else 0 := by
    rcases eq_or_ne j a with h | h
    · simp [h]
    · simp [h]
  simp only [adDerivation_apply, map_sum, map_sub, hterm, sum_sub_distrib, sum_add_distrib, h1, h2]
  ring

theorem laplacian_mem_invariants {p : MvPolynomial (Fin n × Fin n) K}
    (hp : p ∈ invariants (Fin n) K) : laplacian p ∈ invariants (Fin n) K := by
  intro a b hab
  have h : ∀ i j, adDerivation a b (pderiv (i, j) (pderiv (j, i) p)) =
      -((if i = b then pderiv (a, j) (pderiv (j, i) p) else 0) -
        if j = a then pderiv (i, b) (pderiv (j, i) p) else 0) -
      pderiv (i, j) ((if j = b then pderiv (a, i) p else 0) -
        if i = a then pderiv (j, b) p else 0) := fun i j => by
    have e := congrArg (pderiv (i, j)) (pderiv_adDerivation a b (j, i) p)
    rw [hp a b hab, map_zero, map_zero, map_add, pderiv_adDerivation] at e
    linear_combination -e
  simp only [laplacian, map_sum, h, sum_sub_distrib, sum_neg_distrib, map_sub,
    apply_ite (pderiv (R := K) _), map_zero]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true]
  simp only [pderiv_comm _ (a, _)]
  abel

theorem traceDerivative_mem_invariants {p : MvPolynomial (Fin n × Fin n) K}
    (hp : p ∈ invariants (Fin n) K) : traceDerivative p ∈ invariants (Fin n) K := by
  intro a b hab
  have h : ∀ i, adDerivation a b (pderiv (i, i) p) =
      -((if i = b then pderiv (a, i) p else 0) - if i = a then pderiv (i, b) p else 0) :=
    fun i => by
    have e := pderiv_adDerivation a b (i, i) p
    rw [hp a b hab, map_zero] at e
    linear_combination -e
  simp [traceDerivative, h, sum_sub_distrib]

/-- The restriction of the derivative along the identity. -/
theorem restrict_traceDerivative (p : MvPolynomial (Fin n × Fin n) K) :
    MatrixInvariant.restrict (traceDerivative p) = ∑ a, pderiv a (MatrixInvariant.restrict p) := by
  simp [traceDerivative, restrict_pderiv_self]

/-- Derivatives of the Vandermonde product against a family. -/
theorem sum_pderiv_prod_mul (s : Finset (Fin n × Fin n)) (ψ : Fin n → MvPolynomial (Fin n) K) :
    ∑ a, pderiv a (∏ p ∈ s, (X p.2 - X p.1)) * ψ a =
      ∑ p ∈ s, (∏ q ∈ s.erase p, (X q.2 - X q.1)) * (ψ p.2 - ψ p.1) := by
  induction s using Finset.induction with
  | empty => simp
  | insert r s hr ih =>
    rw [prod_insert hr, sum_insert hr, erase_insert hr]
    have h1 : ∀ a, pderiv a ((X r.2 - X r.1) * ∏ p ∈ s, (X p.2 - X p.1)) * ψ a =
        (∏ p ∈ s, (X p.2 - X p.1)) * (pderiv a (X r.2 - X r.1) * ψ a) +
          (X r.2 - X r.1) * (pderiv a (∏ p ∈ s, (X p.2 - X p.1)) * ψ a) := fun a => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    rw [sum_congr rfl fun a _ => h1 a, sum_add_distrib, ← mul_sum, ← mul_sum, ih]
    congr 1
    · congr 1
      simp [pderiv_X, Pi.single_apply, sub_mul, sum_sub_distrib]
    · rw [mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [erase_insert_of_ne (ne_of_mem_of_not_mem hp hr).symm,
        prod_insert (fun e => hr (mem_of_mem_erase e))]
      ring

variable [IsDomain K] [CharZero K] [UniqueFactorizationMonoid K]

omit [UniqueFactorizationMonoid K] [IsDomain K] [CharZero K] in
/-- A partial derivative commutes with a permutation of the variables. -/
theorem pderiv_rename_perm (e : Equiv.Perm (Fin n)) (a : Fin n) (p : MvPolynomial (Fin n) K) :
    pderiv (e a) (rename e p) = rename e (pderiv a p) :=
  pderiv_rename e.injective a p

omit [UniqueFactorizationMonoid K] [IsDomain K] [CharZero K] in
/-- A partial derivative lowers the degree of a homogeneous polynomial by one. -/
theorem isHomogeneous_pderiv {k : ℕ} {p : MvPolynomial (Fin n) K} (hp : p.IsHomogeneous k)
    (a : Fin n) : (pderiv a p).IsHomogeneous (k - 1) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h : Finsupp.weight (1 : Fin n → ℕ) (d + Finsupp.single a 1) = k := hp (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, Pi.one_apply, smul_eq_mul, mul_one] at h
  omega

/-- The Laplacian kills the Vandermonde product. -/
theorem sum_pderiv_pderiv_vandermondeProd :
    ∑ a, pderiv a (pderiv a (vandermondeProd n K)) = 0 := by
  have hhom : (∑ a, pderiv a (pderiv a (vandermondeProd n K))).IsHomogeneous
      ((orderedPairs n).card - 1 - 1) :=
    IsHomogeneous.sum _ _ _ fun a _ => isHomogeneous_pderiv (isHomogeneous_pderiv isHomogeneous_vandermondeProd a) a
  rcases Nat.eq_zero_or_pos (orderedPairs n).card with h | h
  · refine sum_eq_zero fun a _ => ?_
    rw [vandermondeProd, card_eq_zero.1 h, prod_empty, pderiv_one, map_zero]
  refine eq_zero_of_antisymmetric_of_degree_lt (fun i j hij => ?_) hhom (by omega)
  rw [map_sum, ← sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.swap i j) _ _ fun a => ?_
  rw [← pderiv_rename_perm, ← pderiv_rename_perm, rename_vandermondeProd, Equiv.Perm.sign_swap hij]
  simp

omit [UniqueFactorizationMonoid K] [IsDomain K] [CharZero K] in
/-- The sum of the derivatives kills the Vandermonde product. -/
theorem sum_pderiv_vandermondeProd : ∑ a, pderiv a (vandermondeProd n K) = 0 := by
  simpa [vandermondeProd] using sum_pderiv_prod_mul (orderedPairs n)
    (fun _ => (1 : MvPolynomial (Fin n) K))

/-- **The radial part of the Laplacian.** -/
theorem vandermondeProd_mul_restrict_laplacian {p : MvPolynomial (Fin n × Fin n) K}
    (hp : p ∈ invariants (Fin n) K) :
    vandermondeProd n K * MatrixInvariant.restrict (laplacian p) =
      ∑ a, pderiv a (pderiv a (vandermondeProd n K * MatrixInvariant.restrict p)) := by
  set φ := MatrixInvariant.restrict p
  set G : Fin n → Fin n → MvPolynomial (Fin n) K := fun a b =>
    MatrixInvariant.restrict (pderiv (a, b) (pderiv (b, a) p))
  have hG : ∀ a b, a ≠ b → (X a - X b) * G a b = pderiv a φ - pderiv b φ := fun a b hab => by
    have h := pderiv_adDerivation a b (b, a) p
    rw [hp a b hab, map_zero, if_pos rfl, if_pos rfl] at h
    have h' := congrArg MatrixInvariant.restrict h
    simp only [map_zero, map_add, map_sub, restrict_adDerivation, restrict_pderiv_self] at h'
    linear_combination h'
  have hsymm : ∀ a b, G a b = G b a := fun a b => congrArg MatrixInvariant.restrict (pderiv_comm (a, b) (b, a) p)
  have hsum : ∑ a, ∑ b, G a b = ∑ a, pderiv a (pderiv a φ) + 2 * ∑ q ∈ orderedPairs n, G q.1 q.2 := by
    have hsplit : ∀ a b, G a b = (if a = b then G a b else 0) +
        ((if a < b then G a b else 0) + if b < a then G b a else 0) := fun a b => by
      rcases lt_trichotomy a b with h | rfl | h
      · simp [h, h.ne, not_lt.2 h.le]
      · simp
      · simp [h, h.ne', not_lt.2 h.le, hsymm a b]
    rw [sum_congr rfl fun a _ => sum_congr rfl fun b _ => hsplit a b]
    simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true]
    rw [sum_comm (f := fun a b => if b < a then G b a else 0), two_mul]
    congr 1
    · refine sum_congr rfl fun a _ => ?_
      simp only [G, restrict_pderiv_self, φ]
    · simp only [orderedPairs, Finset.sum_filter, Fintype.sum_prod_type]
  have hcross : ∑ a, pderiv a (vandermondeProd n K) * pderiv a φ =
      vandermondeProd n K * ∑ q ∈ orderedPairs n, G q.1 q.2 := by
    rw [vandermondeProd, sum_pderiv_prod_mul, mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [← hG _ _ (mem_filter.1 hq).2.ne', ← hsymm q.1, ← mul_assoc, prod_erase_mul _ _ hq]
  rw [laplacian]
  simp only [map_sum]
  rw [show ∑ x, ∑ x_1, MatrixInvariant.restrict (pderiv (x, x_1) (pderiv (x_1, x) p)) =
    ∑ a, ∑ b, G a b from rfl, hsum]
  simp only [Derivation.leibniz, map_add, smul_eq_mul, sum_add_distrib, ← mul_sum,
    sum_pderiv_pderiv_vandermondeProd, mul_comm (pderiv _ φ) (pderiv _ (vandermondeProd n K)),
    hcross]
  ring

end MatrixInvariant

namespace SlTrace

open MatrixInvariant

variable {n : ℕ}

/-- A derivative of a multiple of a power of the pairing. -/
theorem pderiv_C_mul_pairingForm_pow (σ : Equiv.Perm (Fin n)) (a : Fin n)
    (r : MvPolynomial (Fin n) ℂ) (m : ℕ) :
    pderiv a (C r * pairingForm n σ ^ (m + 1)) =
      C (r * ((m + 1 : ℕ) : MvPolynomial (Fin n) ℂ) * X (σ a)) * pairingForm n σ ^ m := by
  have hd : pderiv a (pairingForm n σ) = C (X (σ a)) := by
    simp [pairingForm, map_sum, pderiv_X, Pi.single_apply]
  rw [pderiv_C_mul, pderiv_pow, hd, Nat.add_sub_cancel, map_mul, map_mul, map_natCast]
  ring

/-- The Laplacian of the coefficients of the alternant. -/
theorem sum_pderiv_pderiv_coeff_alternantSeries (k : ℕ) :
    ∑ a, pderiv a (pderiv a (PowerSeries.coeff (k + 2) (alternantSeries n))) =
      C (∑ a, X a ^ 2) * PowerSeries.coeff k (alternantSeries n) := by
  simp only [coeff_alternantSeries, map_sum, mul_sum, show k + 2 = k + 1 + 1 from rfl,
    pderiv_C_mul_pairingForm_pow]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [← map_sum, ← Equiv.sum_comp σ fun a => X a ^ 2, map_sum, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, ← map_mul]
  refine congrArg (fun r => C r * pairingForm n σ ^ k) ?_
  have hk : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((k + 1 + 1).factorial : ℂ)⁻¹ * (k + 1 + 1 : ℕ) *
      (k + 1 : ℕ) = (Equiv.Perm.sign σ : ℤ) * (k.factorial : ℂ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    have h0 := Nat.cast_ne_zero (R := ℂ).2 k.factorial_ne_zero
    have h1 : ((k + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h2 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [Nat.cast_mul, Nat.cast_mul]
    field_simp
  rw [← hk]
  simp only [map_mul, map_natCast, map_intCast]
  ring

/-- The sum of the derivatives of the coefficients of the alternant. -/
theorem sum_pderiv_coeff_alternantSeries (k : ℕ) :
    ∑ a, pderiv a (PowerSeries.coeff (k + 1) (alternantSeries n)) =
      C (∑ a, X a) * PowerSeries.coeff k (alternantSeries n) := by
  simp only [coeff_alternantSeries, map_sum, mul_sum, pderiv_C_mul_pairingForm_pow]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [← map_sum, ← Equiv.sum_comp σ fun a => X a, map_sum, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, ← map_mul]
  refine congrArg (fun r => C r * pairingForm n σ ^ k) ?_
  have hk : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((k + 1).factorial : ℂ)⁻¹ * (k + 1 : ℕ) =
      (Equiv.Perm.sign σ : ℤ) * (k.factorial : ℂ)⁻¹ := by
    rw [Nat.factorial_succ]
    have h0 := Nat.cast_ne_zero (R := ℂ).2 k.factorial_ne_zero
    have h2 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [Nat.cast_mul]
    field_simp
  rw [← hk]
  simp only [map_mul, map_natCast, map_intCast]
  ring

/-- The kernel of the Laplacian. -/
theorem laplacian_orbitKernel (k : ℕ) :
    laplacian (orbitKernel n (k + 2)) = C (∑ a, X a ^ 2) * orbitKernel n k := by
  rw [orbitKernel, orbitKernel]
  have h1 := extend_mem_invariants (isSymmetric_coeff_orbitSeries n k)
  refine sub_eq_zero.1 (eq_zero_of_restrict_eq_zero (sub_mem
    (laplacian_mem_invariants (extend_mem_invariants _))
    (mul_mem (Subalgebra.algebraMap_mem _ _) h1)) ?_)
  refine (mul_eq_zero.1 (?_ : vandermondeProd n _ * _ = 0)).resolve_left vandermondeProd_ne_zero
  rw [map_sub, mul_sub, vandermondeProd_mul_restrict_laplacian (extend_mem_invariants _),
    restrict_extend, vandermondeProd_mul_coeff_orbitSeries,
    show k + 2 + numPositiveRoots n = k + numPositiveRoots n + 2 by omega,
    sum_pderiv_pderiv_coeff_alternantSeries, map_mul, mul_left_comm, restrict_extend,
    vandermondeProd_mul_coeff_orbitSeries, sub_eq_zero]
  simp [MatrixInvariant.restrict]

/-- The kernel and the derivative along the identity. -/
theorem traceDerivative_orbitKernel (k : ℕ) :
    traceDerivative (orbitKernel n (k + 1)) = C (∑ a, X a) * orbitKernel n k := by
  rw [orbitKernel, orbitKernel]
  have h1 := extend_mem_invariants (isSymmetric_coeff_orbitSeries n k)
  refine sub_eq_zero.1 (eq_zero_of_restrict_eq_zero (sub_mem
    (traceDerivative_mem_invariants (extend_mem_invariants _))
    (mul_mem (Subalgebra.algebraMap_mem _ _) h1)) ?_)
  refine (mul_eq_zero.1 (?_ : vandermondeProd n _ * _ = 0)).resolve_left vandermondeProd_ne_zero
  have h : vandermondeProd n (MvPolynomial (Fin n) ℂ) *
      ∑ a, pderiv a (PowerSeries.coeff (k + 1) (orbitSeries n)) =
      ∑ a, pderiv a (vandermondeProd n (MvPolynomial (Fin n) ℂ) *
        PowerSeries.coeff (k + 1) (orbitSeries n)) := by
    simp only [Derivation.leibniz, smul_eq_mul, sum_add_distrib, ← mul_sum,
      sum_pderiv_vandermondeProd, mul_zero, add_zero]
  rw [map_sub, mul_sub, restrict_traceDerivative, restrict_extend, h,
    vandermondeProd_mul_coeff_orbitSeries,
    show k + 1 + numPositiveRoots n = k + numPositiveRoots n + 1 by omega,
    sum_pderiv_coeff_alternantSeries, map_mul, mul_left_comm, restrict_extend,
    vandermondeProd_mul_coeff_orbitSeries, sub_eq_zero]
  simp [MatrixInvariant.restrict]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (E : ι → Matrix (Fin n) (Fin n) ℂ)
  {K : Type*} [CommRing K] [Algebra ℂ K]

/-- A derivative in the coordinates along `E`. -/
theorem pderiv_coordinates (a : ι) (Q : MvPolynomial (Fin n × Fin n) K) :
    pderiv a (coordinates E Q) =
      ∑ p : Fin n × Fin n, C (algebraMap ℂ K (E a p.1 p.2)) * coordinates E (pderiv p Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [coordinates]
  | add Q Q' hQ hQ' => simp only [map_add, hQ, hQ', mul_add, sum_add_distrib]
  | mul_X Q c hQ =>
    have hX : pderiv a (coordinates E (X c : MvPolynomial (Fin n × Fin n) K)) =
        C (algebraMap ℂ K (E a c.1 c.2)) := by
      rw [coordinates, aeval_X, map_sum, sum_eq_single a (fun b _ hb => by
        rw [pderiv_C_mul, pderiv_X_of_ne hb, mul_zero]) (by simp), pderiv_C_mul, pderiv_X_self,
        mul_one]
    rw [map_mul, Derivation.leibniz, hX, hQ, smul_eq_mul, smul_eq_mul, mul_sum]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add, sum_add_distrib,
      pderiv_X, Pi.single_apply, apply_ite (coordinates E), map_zero, mul_ite, mul_one,
      mul_zero, sum_ite_eq, mem_univ, if_true]
    rw [mul_comm (coordinates E Q)]
    congr 1
    exact sum_congr rfl fun p _ => mul_left_comm _ _ _

/-- **The Laplacian in orthonormal coordinates of the traceless matrices.** -/
theorem sum_pderiv_pderiv_coordinates
    (hE : ∀ i j k l, ∑ a, E a i j * E a k l =
      (if i = l ∧ j = k then 1 else 0) - if i = j ∧ k = l then (n : ℂ)⁻¹ else 0)
    (Q : MvPolynomial (Fin n × Fin n) K) :
    ∑ a, pderiv a (pderiv a (coordinates E Q)) = coordinates E (laplacian Q) -
      C (algebraMap ℂ K (n : ℂ)⁻¹) * coordinates E (traceDerivative (traceDerivative Q)) := by
  have h : ∀ a, pderiv a (pderiv a (coordinates E Q)) =
      ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
        C (algebraMap ℂ K (E a p.1 p.2 * E a q.1 q.2)) *
          coordinates E (pderiv q (pderiv p Q)) := fun a => by
    rw [pderiv_coordinates, map_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [pderiv_C_mul, pderiv_coordinates, mul_sum]
    exact sum_congr rfl fun q _ => by rw [← mul_assoc, ← map_mul C, ← map_mul (algebraMap ℂ K)]
  simp only [h]
  rw [sum_comm]
  simp only [sum_comm (γ := ι), ← sum_mul, ← map_sum, hE]
  simp only [Fintype.sum_prod_type, map_sub, sub_mul, sum_sub_distrib, apply_ite (algebraMap ℂ K),
    map_one, map_zero, apply_ite (C (σ := ι) (R := K)), ite_mul, one_mul, zero_mul, ite_and,
    sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, if_true]
  simp only [laplacian, traceDerivative, map_sum, mul_sum]
  simp only [pderiv_comm]

/-- **The strut rule.** For a family orthonormal and complete among the traceless matrices, a
squared length of the coordinates goes to that of the traceless part of the weight. -/
theorem orbitPolynomial_sum_sq_mul
    (hE : ∀ i j k l, ∑ a, E a i j * E a k l =
      (if i = l ∧ j = k then 1 else 0) - if i = j ∧ k = l then (n : ℂ)⁻¹ else 0)
    (f : MvPolynomial ι ℂ) :
    orbitPolynomial E ((∑ a, X a ^ 2) * f) =
      ((∑ i, X i ^ 2) - C (n : ℂ)⁻¹ * (∑ i, X i) ^ 2) * orbitPolynomial E f := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
  | monomial e r =>
    simp only [sum_mul, X_pow_eq_monomial, monomial_mul, one_mul, map_sum, orbitPolynomial,
      kernelPolynomial_monomial, map_add, Finsupp.degree_single]
    generalize hk : e.degree = k
    generalize hP : coordinates E (K := MvPolynomial (Fin n) ℂ) (orbitKernel n (2 + k)) = P
    have hterm : ∀ a, C (r * ((∏ b, ((Finsupp.single a 2 + e : ι →₀ ℕ) b).factorial : ℕ) : ℂ)) *
        coeff (Finsupp.single a 2 + e) P =
        C (r * ((∏ b, (e b).factorial : ℕ) : ℂ)) * coeff e (pderiv a (pderiv a P)) := fun a => by
      rw [coeff_pderiv, coeff_pderiv,
        show e + Finsupp.single a 1 + Finsupp.single a 1 = Finsupp.single a 2 + e by
          rw [add_assoc, ← Finsupp.single_add, add_comm],
        ← mul_prod_erase _ _ (mem_univ a), ← mul_prod_erase _ _ (mem_univ a),
        prod_congr rfl (g := fun b => (e b).factorial) fun b hb => by
          simp [ne_of_mem_erase hb]]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same]
      rw [Nat.add_comm 2 (e a), Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      simp only [map_mul, map_add, map_natCast, map_one]
      ring
    rw [sum_congr rfl fun a _ => hterm a, ← mul_sum, ← coeff_sum, ← hP,
      sum_pderiv_pderiv_coordinates E hE, Nat.add_comm 2 k, laplacian_orbitKernel,
      traceDerivative_orbitKernel]
    rw [show traceDerivative (C (∑ a, X a) * orbitKernel n (k + 1)) =
        C (∑ a, X a) * traceDerivative (orbitKernel n (k + 1)) by
          simp [traceDerivative, mul_sum],
      traceDerivative_orbitKernel, coordinates, map_mul, map_mul, map_mul, aeval_C, aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, coeff_sub, coeff_C_mul, coeff_C_mul,
      coeff_C_mul, map_mul (aeval _), aeval_C, MvPolynomial.algebraMap_eq, coeff_C_mul]
    simp only [X_pow_eq_monomial]
    ring

end SlTrace

end
