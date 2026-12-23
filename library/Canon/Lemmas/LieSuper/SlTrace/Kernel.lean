/-
Traces and orbit averages of symmetrised products for `sl_n`.
-/
import Canon.Lemmas.LieSuper.SlTrace.Extension
import Canon.Lemmas.LieSuper.SlTrace.Series
import Canon.Lemmas.LieSuper.SlTwoTrace.Symmetrized
import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# Traces of symmetrised products for `sl_n`

The invariant extensions of the coefficients of the trace and orbit series are pairing kernels:
against a polynomial in the coordinates of a family of matrices they give polynomials in the
weight `μ`. At `μ = λ + ρ` the first is the trace in `V_λ` of the symmetrised product.

## Main definitions and results

* `SlTrace.kernelPolynomial`, `SlTrace.orbitPolynomial`, `SlTrace.tracePolynomial`
* `SlTrace.eval_tracePolynomial_prod`: the trace of a symmetrised product.
-/

noncomputable section

open Finset MvPolynomial MatrixInvariant

namespace SlTrace

/-- The coefficient of a content in the sum over the words is the sum over the rearrangements,
over their number. -/
theorem sum_perm_eq_prod_factorial_mul_sum {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {k : ℕ} (G : (Fin k → ι) → R) (f : Fin k → ι) :
    ∑ σ : Equiv.Perm (Fin k), G (f ∘ σ) =
      ((∏ a, (SlTwoTrace.content f a).factorial : ℕ) : R) *
        coeff (SlTwoTrace.content f) (∑ g : Fin k → ι, C (G g) * ∏ i, X (g i)) := by
  have hX : ∀ g : Fin k → ι,
      (∏ i, X (g i) : MvPolynomial ι R) = monomial (SlTwoTrace.content g) 1 := fun g => by
    simp only [SlTwoTrace.content, X, monomial_sum_one]
  simp only [coeff_sum, hX, C_mul_monomial, mul_one, coeff_monomial, mul_sum, mul_ite, mul_zero]
  rw [← sum_filter]
  have hmem : ∀ σ : Equiv.Perm (Fin k), SlTwoTrace.content (f ∘ σ) = SlTwoTrace.content f :=
    fun σ => Equiv.sum_comp σ fun i => Finsupp.single (f i) 1
  rw [← sum_fiberwise_of_maps_to
    (t := univ.filter fun g : Fin k → ι => SlTwoTrace.content g = SlTwoTrace.content f)
    (g := fun σ : Equiv.Perm (Fin k) => f ∘ σ) fun σ _ => mem_filter.2 ⟨mem_univ _, hmem σ⟩]
  refine sum_congr rfl fun g hg => ?_
  rw [sum_congr rfl (g := fun _ => G g) fun σ hσ => by rw [(mem_filter.1 hσ).2], sum_const,
    nsmul_eq_mul]
  congr 2
  obtain ⟨σ₀, hσ₀⟩ := SlTwoTrace.exists_perm_of_content_eq (mem_filter.1 hg).2.symm
  have hstab : (univ.filter fun σ : Equiv.Perm (Fin k) => f ∘ σ = f).card =
      ∏ a, (SlTwoTrace.content f a).factorial := by
    rw [← Fintype.card_subtype, DomMulAct.stabilizer_card]
    exact prod_congr rfl fun a _ => by rw [Fintype.card_subtype, SlTwoTrace.content_apply]
  rw [← hstab]
  refine card_equiv (Equiv.mulRight σ₀⁻¹) fun σ => ?_
  simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulRight, Equiv.Perm.coe_mul, ← hσ₀]
  constructor
  · intro h'
    funext i
    simpa using congrFun h' (σ₀⁻¹ i)
  · intro h'
    funext i
    simpa using congrFun h' (σ₀ i)

variable {n : ℕ} {ι : Type*} (E : ι → Matrix (Fin n) (Fin n) ℂ)

/-- A polynomial in the entries as one in the coordinates along the family `E`. -/
def coordinates [Fintype ι] {K : Type*} [CommRing K] [Algebra ℂ K] :
    MvPolynomial (Fin n × Fin n) K →ₐ[K] MvPolynomial ι K :=
  aeval fun p => ∑ a, C (algebraMap ℂ K (E a p.1 p.2)) * X a

/-- The invariant extension of a coefficient of the orbit series. -/
def orbitKernel (n k : ℕ) : MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) ℂ) :=
  extend _ (isSymmetric_coeff_orbitSeries n k)

/-- The invariant extension of a coefficient of the trace series. -/
def traceKernel (n k : ℕ) : MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) ℂ) :=
  extend _ (isSymmetric_coeff_traceSeries n k)

variable [Fintype ι]

/-- The pairing of polynomials in the coordinates with kernels of each degree. -/
def kernelPolynomial (Q : ℕ → MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) ℂ)) :
    MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ :=
  (basisMonomials ι ℂ).constr ℂ fun e =>
    C ((∏ a, (e a).factorial : ℕ) : ℂ) * coeff e (coordinates E (Q e.degree))

/-- The value of the pairing on a monomial. -/
theorem kernelPolynomial_monomial
    (Q : ℕ → MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) ℂ)) (e : ι →₀ ℕ) (r : ℂ) :
    kernelPolynomial E Q (monomial e r) =
      C (r * ((∏ a, (e a).factorial : ℕ) : ℂ)) * coeff e (coordinates E (Q e.degree)) := by
  have h : monomial e r = r • basisMonomials ι ℂ e := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [kernelPolynomial, h, map_smul, Module.Basis.constr_basis, smul_eq_C_mul, map_mul, mul_assoc]

/-- The orbit average as a polynomial in the weight. -/
def orbitPolynomial : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ :=
  kernelPolynomial E (orbitKernel n)

/-- The trace of a symmetrised product as a polynomial in the weight. -/
def tracePolynomial : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ :=
  kernelPolynomial E (traceKernel n)

omit [Fintype ι] in
/-- A change of coefficients keeps invariance. -/
theorem map_mem_invariants {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    {p : MvPolynomial (Fin n × Fin n) K} (hp : p ∈ invariants (Fin n) K) :
    MvPolynomial.map φ p ∈ invariants (Fin n) L := fun a b hab => by
  have h := congrArg (MvPolynomial.map φ) (hp a b hab)
  simpa [adDerivation_apply, pderiv_map] using h

omit [Fintype ι] in
/-- A change of coefficients commutes with the restriction. -/
theorem restrict_map {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (p : MvPolynomial (Fin n × Fin n) K) :
    MatrixInvariant.restrict (MvPolynomial.map φ p) = MvPolynomial.map φ (MatrixInvariant.restrict p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [MatrixInvariant.restrict]
  | add p q hp hq => simp [hp, hq]
  | mul_X p c hp => simp [hp, apply_ite (MvPolynomial.map φ)]

/-- **The trace of a symmetrised product.** For a linear map to matrices preserving brackets
whose powers of diagonal matrices have the traces given by the trace series at `μ`, the value at
`μ` of the trace polynomial of a product of variables is the average over the orders of the trace
of the product of the images of the matrices `E a`. -/
theorem eval_tracePolynomial_prod {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (hρ : ∀ x y, ρ (x * y - y * x) = ρ x * ρ y - ρ y * ρ x) (μ : Fin n → ℂ)
    (hchar : ∀ (k : ℕ) (x : Fin n → ℂ), Matrix.trace (ρ (Matrix.diagonal x) ^ k) =
      (k.factorial : ℂ) *
        eval x (MvPolynomial.map (eval μ) (PowerSeries.coeff k (traceSeries n))))
    {k : ℕ} (f : Fin k → ι) :
    eval μ (tracePolynomial E (∏ i, X (f i))) = (k.factorial : ℂ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin k), Matrix.trace (List.ofFn fun i => ρ (E (f (σ i)))).prod := by
  classical
  set M : Matrix κ κ (MvPolynomial (Fin n × Fin n) ℂ) :=
    ∑ p : Fin n × Fin n, (X p : MvPolynomial (Fin n × Fin n) ℂ) • (ρ (Matrix.single p.1 p.2 1)).map C with hM
  set q : MvPolynomial (Fin n × Fin n) ℂ := C (k.factorial : ℂ)⁻¹ * Matrix.trace (M ^ k) with hq
  have hev : ∀ z : Fin n × Fin n → ℂ, M.map (eval z) = ρ (Matrix.of fun i j => z (i, j)) :=
    fun z => by
    have hz : Matrix.of (fun i j => z (i, j)) = ∑ p : Fin n × Fin n,
        z p • Matrix.single p.1 p.2 (1 : ℂ) := Matrix.ext fun i j => by
      simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Fintype.sum_eq_single (i, j) fun p hp => if_neg fun h => hp (Prod.ext h.1 h.2)]
      simp
    rw [hz, map_sum]
    simp only [map_smul]
    refine Matrix.ext fun u v => ?_
    simp [hM, Matrix.sum_apply]
  have hmapD : ∀ a b, M.map (adDerivation a b) =
      (ρ (Matrix.single a b 1)).map C * M - M * (ρ (Matrix.single a b 1)).map C := fun a b => by
    refine Matrix.ext fun u v => MvPolynomial.funext fun z => ?_
    have h1 : eval z (adDerivation a b (M u v)) = ∑ p : Fin n × Fin n,
        eval z (adDerivation a b (X p)) * ρ (Matrix.single p.1 p.2 1) u v := by
      simp [hM, Matrix.sum_apply, Derivation.leibniz, mul_comm]
    have h2 : ∀ p : Fin n × Fin n, eval z (adDerivation a b (X p)) =
        (Matrix.single a b (1 : ℂ) * Matrix.of (fun i j : Fin n => z (i, j)) -
          Matrix.of (fun i j : Fin n => z (i, j)) * Matrix.single a b 1 :
          Matrix (Fin n) (Fin n) ℂ) p.1 p.2 := fun p => by
      have h := congrFun₂ (map_adDerivation_mvPolynomialX (K := ℂ) a b) p.1 p.2
      rw [Matrix.map_apply, Matrix.mvPolynomialX_apply] at h
      rw [h]
      simp [Matrix.mul_apply, Matrix.single_apply, apply_ite (eval z)]
    set Z := Matrix.single a b (1 : ℂ) * Matrix.of (fun i j => z (i, j)) -
      Matrix.of (fun i j => z (i, j)) * Matrix.single a b 1
    have h3 : ∑ p : Fin n × Fin n, Z p.1 p.2 • Matrix.single p.1 p.2 (1 : ℂ) = Z :=
      Matrix.ext fun i j => by
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero]
        rw [Fintype.sum_eq_single (i, j) fun p hp => if_neg fun h => hp (Prod.ext h.1 h.2)]
        simp
    have hMz := hev z
    rw [Matrix.map_apply, h1]
    simp only [h2]
    have h4 := congrArg (fun A => ρ A u v) h3
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h4
    rw [h4, hρ, ← hMz]
    simp [Matrix.mul_apply]
  have hpow : ∀ a b, ∀ j, (M ^ j).map (adDerivation a b) =
      (ρ (Matrix.single a b 1)).map C * M ^ j - M ^ j * (ρ (Matrix.single a b 1)).map C := by
    intro a b j
    induction j with
    | zero =>
      rw [pow_zero, mul_one, one_mul, sub_self]
      refine Matrix.ext fun u v => ?_
      simp [Matrix.one_apply, apply_ite (adDerivation a b (K := ℂ))]
    | succ j ih =>
      have hmul : ∀ A B : Matrix κ κ (MvPolynomial (Fin n × Fin n) ℂ),
          (A * B).map (adDerivation a b) =
            A.map (adDerivation a b) * B + A * B.map (adDerivation a b) := fun A B => by
        refine Matrix.ext fun u v => ?_
        simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
          Derivation.leibniz, smul_eq_mul, ← sum_add_distrib]
        exact sum_congr rfl fun c _ => by ring
      rw [pow_succ, hmul, ih, hmapD]
      noncomm_ring
  have hqi : q ∈ invariants (Fin n) ℂ := fun a b _ => by
    have h : adDerivation a b (Matrix.trace (M ^ k)) =
        Matrix.trace ((M ^ k).map (adDerivation a b)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]
    rw [hq, ← smul_eq_C_mul, Derivation.map_smul, h, hpow, Matrix.trace_sub, Matrix.trace_mul_comm,
      sub_self, smul_zero]
  have hevpow : ∀ z : Fin n × Fin n → ℂ, eval z (Matrix.trace (M ^ k)) =
      Matrix.trace (ρ (Matrix.of fun i j => z (i, j)) ^ k) := fun z => by
    rw [← hev, ← RingHom.mapMatrix_apply, ← map_pow]
    simp only [Matrix.trace, Matrix.diag_apply, map_sum, RingHom.mapMatrix_apply, Matrix.map_apply]
  have hres : MatrixInvariant.restrict q = MvPolynomial.map (eval μ) (PowerSeries.coeff k (traceSeries n)) := by
    refine MvPolynomial.funext fun x => ?_
    have h1 : eval x (MatrixInvariant.restrict q) = eval (fun p => if p.1 = p.2 then x p.1 else 0) q := by
      induction q using MvPolynomial.induction_on with
      | C r => simp [MatrixInvariant.restrict]
      | add p q hp hq => simp [hp, hq]
      | mul_X p c hp => simp [hp, apply_ite (eval x)]
    rw [h1, hq, map_mul, eval_C, hevpow,
      show (Matrix.of fun i j => if i = j then x i else 0) = Matrix.diagonal x from
        Matrix.ext fun i j => by simp [Matrix.diagonal_apply], hchar, inv_mul_cancel_left₀
        (Nat.cast_ne_zero.2 k.factorial_ne_zero)]
  have hK : MvPolynomial.map (eval μ) (traceKernel n k) = q := by
    rw [traceKernel]
    have h1 : MvPolynomial.map (eval μ) (extend _ (isSymmetric_coeff_traceSeries n k)) ∈
        invariants (Fin n) ℂ := map_mem_invariants _ (extend_mem_invariants _)
    exact sub_eq_zero.1 (eq_zero_of_restrict_eq_zero (sub_mem h1 hqi)
      (by rw [map_sub, restrict_map, restrict_extend, hres, sub_self]))
  have hX : (∏ i, X (f i) : MvPolynomial ι ℂ) = monomial (SlTwoTrace.content f) 1 := by
    simp only [SlTwoTrace.content, X, monomial_sum_one]
  have hdeg : (SlTwoTrace.content f).degree = k := by
    simp [SlTwoTrace.content, map_sum]
  rw [hX, tracePolynomial, kernelPolynomial_monomial, hdeg, one_mul, map_mul, eval_C]
  have hcoord : MvPolynomial.map (eval μ) (coordinates E (traceKernel n k)) =
      coordinates E q := by
    rw [← hK]
    induction traceKernel n k using MvPolynomial.induction_on with
    | C r => simp [coordinates]
    | add p q hp hq => simp [hp, hq]
    | mul_X p c hp => simp [coordinates, map_sum] at hp ⊢; simp [hp]
  have hsum : coordinates E q =
      ∑ g : Fin k → ι, C ((k.factorial : ℂ)⁻¹ *
        Matrix.trace (List.ofFn fun i => ρ (E (g i))).prod) * ∏ i, X (g i) := by
    refine MvPolynomial.funext fun t => ?_
    have h1 : eval t (coordinates E q) = eval (fun p => ∑ a, E a p.1 p.2 * t a) q := by
      induction q using MvPolynomial.induction_on with
      | C r => simp [coordinates]
      | add p q hp hq => simp [hp, hq]
      | mul_X p c hp => simp [coordinates] at hp ⊢; simp [hp]
    rw [h1, hq, map_mul, eval_C, hevpow,
      show (Matrix.of fun i j => ∑ a, E a i j * t a) = ∑ a, t a • E a from
        Matrix.ext fun i j => by simp [Matrix.sum_apply, mul_comm],
      map_sum]
    simp only [map_smul]
    rw [SlTwoTrace.sum_smul_pow, Matrix.trace_sum, mul_sum, map_sum]
    refine sum_congr rfl fun g _ => ?_
    simp only [Matrix.trace_smul, smul_eq_mul, map_mul, eval_C, map_prod, eval_X]
    ring
  rw [← coeff_map, hcoord, hsum, ← sum_perm_eq_prod_factorial_mul_sum, mul_sum]
  rfl

end SlTrace

end
