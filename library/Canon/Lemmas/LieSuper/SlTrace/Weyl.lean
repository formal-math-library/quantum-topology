/-
The Weyl group acts on the trace polynomials of `sl_n` by its sign.
-/
import Canon.Lemmas.LieSuper.SlTrace.Kernel
import Canon.Lemmas.WRT.GaussianShift.Cartan

/-!
# The Weyl symmetry of traces of symmetrised products

A permutation of the entries of the weight `μ` multiplies the trace polynomial, which contains the
dimension, by its sign. Times the product of the differences it is therefore invariant, and it
vanishes where two entries agree: at a point of the weight lattice it is the value at the dominant
representative, and zero on the walls.

## Main results

* `SlTrace.rename_tracePolynomial`
* `SlTrace.eval_comp_vandermondeProd_mul`, `SlTrace.eval_vandermondeProd_mul_eq_zero`
* `SlTrace.eval_cartanPullback`
* `SlTrace.eval_weylDenominator_mul_prod_eq`, `SlTrace.eval_weylDenominator_mul_prod_eq_zero`
* `SlTrace.eval_weylDenominator_mul_eq`: the same for a map that is such a product on monomials.
-/

noncomputable section

open Finset MvPolynomial MatrixInvariant

namespace SlTrace

variable {n : ℕ}

/-- A permutation of the weight multiplies the alternant by its sign. -/
theorem map_rename_alternantSeries (τ : Equiv.Perm (Fin n)) (k : ℕ) :
    MvPolynomial.map (rename (R := ℂ) τ).toRingHom (PowerSeries.coeff k (alternantSeries n)) =
      C (C ((Equiv.Perm.sign τ : ℤ) : ℂ)) * PowerSeries.coeff k (alternantSeries n) := by
  rw [coeff_alternantSeries, map_sum, mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  have hf : MvPolynomial.map (rename (R := ℂ) τ).toRingHom (pairingForm n σ) =
      pairingForm n (τ * σ) := by
    simp only [pairingForm, map_sum, map_mul, map_C, map_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, rename_X, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Equiv.coe_mulLeft, map_mul, map_pow, hf, map_C, ← mul_assoc, ← map_mul, ← map_mul]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C]
  congr 3
  rw [map_mul, Units.val_mul, Int.cast_mul, ← mul_assoc, ← mul_assoc, ← Int.cast_mul,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]

/-- A permutation of the weight multiplies the orbit series by its sign. -/
theorem map_rename_orbitSeries (τ : Equiv.Perm (Fin n)) (k : ℕ) :
    MvPolynomial.map (rename (R := ℂ) τ).toRingHom (PowerSeries.coeff k (orbitSeries n)) =
      C (C ((Equiv.Perm.sign τ : ℤ) : ℂ)) * PowerSeries.coeff k (orbitSeries n) := by
  have h := map_rename_alternantSeries τ (k + numPositiveRoots n)
  rw [← vandermondeProd_mul_coeff_orbitSeries, map_mul, mul_left_comm] at h
  have hv : MvPolynomial.map (rename (R := ℂ) τ).toRingHom
      (vandermondeProd n (MvPolynomial (Fin n) ℂ)) = vandermondeProd n (MvPolynomial (Fin n) ℂ) :=
    by simp [vandermondeProd]
  rw [hv] at h
  exact mul_left_cancel₀ vandermondeProd_ne_zero h

/-- A permutation of the weight multiplies the trace series by its sign. -/
theorem map_rename_traceSeries (τ : Equiv.Perm (Fin n)) (k : ℕ) :
    MvPolynomial.map (rename (R := ℂ) τ).toRingHom (PowerSeries.coeff k (traceSeries n)) =
      C (C ((Equiv.Perm.sign τ : ℤ) : ℂ)) * PowerSeries.coeff k (traceSeries n) := by
  set φ := MvPolynomial.map (σ := Fin n) (rename (R := ℂ) τ).toRingHom
  have hden : PowerSeries.map φ (denominatorLift n) = denominatorLift n :=
    PowerSeries.ext fun j => by
    simp only [φ, denominatorLift, PowerSeries.coeff_map, MvPolynomial.map_map]
    congr 2
    exact RingHom.ext fun r => by simp
  have horb : PowerSeries.map φ (orbitSeries n) =
      PowerSeries.C (C (C ((Equiv.Perm.sign τ : ℤ) : ℂ))) * orbitSeries n :=
    PowerSeries.ext fun j => by
      rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul]
      exact map_rename_orbitSeries τ j
  have h := congrArg (PowerSeries.map φ) (denominatorLift_mul_traceSeries n)
  rw [map_mul, hden, horb, ← denominatorLift_mul_traceSeries, mul_left_comm] at h
  have hne : denominatorLift n ≠ 0 := fun h0 => by
    have h1 := congrArg PowerSeries.constantCoeff h0
    rw [map_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_denominatorSeries, map_one] at h1
    exact one_ne_zero h1
  have h2 := congrArg (PowerSeries.coeff k) (mul_left_cancel₀ hne h)
  rwa [PowerSeries.coeff_map, PowerSeries.coeff_C_mul] at h2

/-- A permutation of the weight multiplies an invariant extension by the sign by which it
multiplies its restriction. -/
theorem map_rename_extend (τ : Equiv.Perm (Fin n))
    {p : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ)}
    (hp : p.IsSymmetric)
    (h : MvPolynomial.map (rename (R := ℂ) τ).toRingHom p =
      C (C ((Equiv.Perm.sign τ : ℤ) : ℂ)) * p) :
    MvPolynomial.map (rename (R := ℂ) τ).toRingHom (extend p hp) =
      C (C ((Equiv.Perm.sign τ : ℤ) : ℂ)) * extend p hp := by
  refine sub_eq_zero.1 (eq_zero_of_restrict_eq_zero
    (sub_mem (map_mem_invariants _ (extend_mem_invariants hp))
      (mul_mem (Subalgebra.algebraMap_mem _ _) (extend_mem_invariants hp))) ?_)
  rw [map_sub, map_mul, restrict_map, restrict_extend, h, sub_eq_zero]
  simp [MatrixInvariant.restrict]

variable {ι : Type*} [Fintype ι] (E : ι → Matrix (Fin n) (Fin n) ℂ)

/-- The pairing with kernels that a permutation multiplies by its sign is multiplied so. -/
theorem rename_kernelPolynomial
    (Q : ℕ → MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) ℂ)) (τ : Equiv.Perm (Fin n))
    (hQ : ∀ k, MvPolynomial.map (rename (R := ℂ) τ).toRingHom (Q k) =
      C (C ((Equiv.Perm.sign τ : ℤ) : ℂ)) * Q k) (f : MvPolynomial ι ℂ) :
    rename τ (kernelPolynomial E Q f) =
      C ((Equiv.Perm.sign τ : ℤ) : ℂ) * kernelPolynomial E Q f := by
  induction f using MvPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  | monomial e r =>
    set φ : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ := (rename (R := ℂ) τ).toRingHom
    have hφ : ∀ c : ℂ, φ (C c) = C c := fun c => rename_C _ c
    have hX : ∀ u, MvPolynomial.map φ (coordinates E (X u)) =
        coordinates (K := MvPolynomial (Fin n) ℂ) E (X u) := fun u => by
      rw [coordinates, aeval_X, map_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [map_mul, map_C, map_X, MvPolynomial.algebraMap_eq, hφ]
    have hc : ∀ q : MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) ℂ),
        MvPolynomial.map φ (coordinates E q) = coordinates E (MvPolynomial.map φ q) := fun q => by
      induction q using MvPolynomial.induction_on with
      | C r =>
        rw [map_C, coordinates, aeval_C, aeval_C, MvPolynomial.algebraMap_eq, map_C]
      | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
      | mul_X p c hp => rw [map_mul, map_mul, map_mul, map_X, map_mul, hp, hX]
    have h : rename τ (coeff e (coordinates E (Q e.degree))) =
        C ((Equiv.Perm.sign τ : ℤ) : ℂ) * coeff e (coordinates E (Q e.degree)) := by
      have h1 := congrArg (coeff e) (hc (Q e.degree))
      rw [coeff_map, hQ, map_mul, show coordinates E
          (C (C ((Equiv.Perm.sign τ : ℤ) : ℂ)) :
            MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) ℂ)) =
          C (C ((Equiv.Perm.sign τ : ℤ) : ℂ)) from aeval_C _ _, coeff_C_mul] at h1
      exact h1
    rw [kernelPolynomial_monomial, map_mul, rename_C, h, mul_left_comm]

/-- **A permutation of the weight multiplies the trace polynomial by its sign.** -/
theorem rename_tracePolynomial (τ : Equiv.Perm (Fin n)) (f : MvPolynomial ι ℂ) :
    rename τ (tracePolynomial E f) = C ((Equiv.Perm.sign τ : ℤ) : ℂ) * tracePolynomial E f :=
  rename_kernelPolynomial E _ τ (fun k => map_rename_extend τ _ (map_rename_traceSeries τ k)) f

omit [Fintype ι] in
/-- The product of the differences times a polynomial that permutations multiply by their sign has
the same value at all permutations of a weight. -/
theorem eval_comp_vandermondeProd_mul {P : MvPolynomial (Fin n) ℂ}
    (hP : ∀ τ : Equiv.Perm (Fin n), rename τ P = C ((Equiv.Perm.sign τ : ℤ) : ℂ) * P)
    (τ : Equiv.Perm (Fin n)) (μ : Fin n → ℂ) :
    eval (μ ∘ τ) (vandermondeProd n ℂ * P) = eval μ (vandermondeProd n ℂ * P) := by
  rw [← eval_rename, map_mul, rename_vandermondeProd, hP, mul_mul_mul_comm, ← map_mul,
    ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, map_one,
    one_mul]

omit [Fintype ι] in
/-- The product of the differences vanishes where two entries of the weight agree. -/
theorem eval_vandermondeProd_mul_eq_zero {μ : Fin n → ℂ} {i j : Fin n} (hij : i ≠ j)
    (h : μ i = μ j) (P : MvPolynomial (Fin n) ℂ) : eval μ (vandermondeProd n ℂ * P) = 0 := by
  rw [map_mul, vandermondeProd, map_prod]
  refine mul_eq_zero_of_left ?_ _
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact prod_eq_zero (i := (i, j)) (by simp [orderedPairs, hlt]) (by simp [h])
  · exact prod_eq_zero (i := (j, i)) (by simp [orderedPairs, hlt]) (by simp [h])

omit [Fintype ι] in
/-- The value of a pullback to the orthogonal coordinates of a colour. -/
theorem eval_cartanPullback {S : Type*} [Fintype S] [DecidableEq S] (x : S)
    (t : S × Fin (n - 1) → ℂ) (P : MvPolynomial (Fin n) ℂ) :
    eval t (MvPolynomial.cartanPullback x P) =
      eval (fun i => ∑ j, t (x, j) * cartanVector ℂ i j) P := by
  have hX : ∀ i : Fin n, eval t (MvPolynomial.cartanPullback x (X i)) =
      ∑ j, t (x, j) * cartanVector ℂ i j := fun i => by
    rw [cartanPullback, linearSubstitution, aeval_X, map_sum, Fintype.sum_prod_type,
      sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
    simp [mul_comm]
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p c hp => rw [map_mul, map_mul, hp, hX, map_mul, eval_X]

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [Fintype ι] in
/-- **The value at a Weyl representative.** Two points whose weights in each colour are
permutations of each other give the same value to the Weyl denominator times pullbacks of
polynomials that permutations multiply by their sign. -/
theorem eval_weylDenominator_mul_prod_eq {P : S → MvPolynomial (Fin n) ℂ}
    (hP : ∀ x, ∀ τ : Equiv.Perm (Fin n),
      rename τ (P x) = C ((Equiv.Perm.sign τ : ℤ) : ℂ) * P x)
    {t t' : S × Fin (n - 1) → ℂ} (τ : S → Equiv.Perm (Fin n))
    (h : ∀ x i, ∑ j, t' (x, j) * cartanVector ℂ i j = ∑ j, t (x, j) * cartanVector ℂ (τ x i) j) :
    eval t' (weylDenominator ℂ S n * ∏ x, cartanPullback x (P x)) =
      eval t (weylDenominator ℂ S n * ∏ x, cartanPullback x (P x)) := by
  rw [weylDenominator, ← prod_mul_distrib, map_prod, map_prod]
  refine prod_congr rfl fun x _ => ?_
  rw [← map_mul, eval_cartanPullback, eval_cartanPullback, ← eval_comp_vandermondeProd_mul (hP x)
    (τ x) fun i => ∑ j, t (x, j) * cartanVector ℂ i j]
  exact congrArg (fun μ => eval μ _) (funext (h x))

omit [Fintype ι] in
/-- **Zero on the walls.** Where two entries of the weight of a colour agree the Weyl denominator
vanishes, and with it the product. -/
theorem eval_weylDenominator_mul_prod_eq_zero {t : S × Fin (n - 1) → ℂ} {x : S} {i k : Fin n}
    (hik : i ≠ k) (h : ∑ j, t (x, j) * cartanVector ℂ i j = ∑ j, t (x, j) * cartanVector ℂ k j)
    (P : MvPolynomial (S × Fin (n - 1)) ℂ) : eval t (weylDenominator ℂ S n * P) = 0 := by
  rw [weylDenominator, map_mul, map_prod]
  refine mul_eq_zero_of_left (prod_eq_zero (mem_univ x) ?_) _
  rw [eval_cartanPullback]
  simpa using eval_vandermondeProd_mul_eq_zero (μ := fun i => ∑ j, t (x, j) * cartanVector ℂ i j)
    hik h 1

omit [Fintype ι] in
/-- **The value at a Weyl representative, several colours.** A linear map that on monomials is a
product over the colours of pullbacks of polynomials that permutations multiply by their sign,
times the Weyl denominator, has one value at points with permuted weights. -/
theorem eval_weylDenominator_mul_eq {κ : Type*}
    {Φ : MvPolynomial κ ℂ →ₗ[ℂ] MvPolynomial (S × Fin (n - 1)) ℂ}
    {P : (κ →₀ ℕ) → S → MvPolynomial (Fin n) ℂ}
    (hΦ : ∀ e, Φ (monomial e 1) = ∏ x, cartanPullback x (P e x))
    (hP : ∀ e x, ∀ τ : Equiv.Perm (Fin n),
      rename τ (P e x) = C ((Equiv.Perm.sign τ : ℤ) : ℂ) * P e x)
    {t t' : S × Fin (n - 1) → ℂ} (τ : S → Equiv.Perm (Fin n))
    (h : ∀ x i, ∑ j, t' (x, j) * cartanVector ℂ i j = ∑ j, t (x, j) * cartanVector ℂ (τ x i) j)
    (f : MvPolynomial κ ℂ) :
    eval t' (weylDenominator ℂ S n * Φ f) = eval t (weylDenominator ℂ S n * Φ f) := by
  induction f using MvPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  | monomial e r =>
    rw [show monomial e r = r • monomial e (1 : ℂ) by rw [smul_monomial, smul_eq_mul, mul_one],
      map_smul, hΦ, mul_smul_comm, smul_eval, smul_eval,
      eval_weylDenominator_mul_prod_eq (hP e) τ h]

end SlTrace

end
