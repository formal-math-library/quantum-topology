/-
Traces and orbit averages in several colours on the Cartan subalgebra.
-/
import Canon.Lemmas.LieSuper.SlTrace.Derivative
import Canon.Lemmas.LieSuper.SlTrace.Radial
import Canon.Lemmas.WRT.GaussianShift.CartanBox
import Mathlib.Algebra.Order.Antidiag.Pi

/-!
# Traces and orbit averages of `sl_n` in several colours

A polynomial in one vector for each colour gives the products over the colours of the traces, or of
the orbit averages, as polynomials in the orthogonal coordinates of the weights.

## Main definitions and results

* `MvPolynomial.colourProd`
* `SlTrace.orbitColours`, `SlTrace.traceColours`, `SlTrace.operatorPart`
* `SlTrace.orbitColours_sum_sq_mul`: the strut rule.
* `SlTrace.isHomogeneous_orbitColours`
* `SlTrace.orbitColours_eq_sum_diffOperator`
* `SlTrace.diffOperator_operatorPart_weylDenominator`
-/

noncomputable section

open Finset

namespace MvPolynomial

variable {S ι τ K : Type*} [Fintype S] [Fintype ι] [CommRing K]

/-- The exponents of one colour. -/
def colourPart (e : S × ι →₀ ℕ) (x : S) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun a => e (x, a)

/-- A linear map for each colour, multiplied over the colours on monomials. -/
def colourProd (φ : S → MvPolynomial ι K →ₗ[K] MvPolynomial τ K) :
    MvPolynomial (S × ι) K →ₗ[K] MvPolynomial τ K :=
  (basisMonomials (S × ι) K).constr K fun e => ∏ x, φ x (monomial (colourPart e x) 1)

/-- The product on a monomial. -/
theorem colourProd_monomial (φ : S → MvPolynomial ι K →ₗ[K] MvPolynomial τ K) (e : S × ι →₀ ℕ)
    (r : K) :
    colourProd φ (monomial e r) = r • ∏ x, φ x (monomial (colourPart e x) 1) := by
  have h : monomial e r = r • basisMonomials (S × ι) K e := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [colourProd, h, map_smul, Module.Basis.constr_basis]

/-- The degree is the sum of those of the colours. -/
theorem sum_degree_colourPart (e : S × ι →₀ ℕ) : ∑ x, (colourPart e x).degree = e.degree := by
  simp [colourPart, Finsupp.degree_eq_sum, Fintype.sum_prod_type]

/-- A factor that every map carries over in the variables of one colour. -/
theorem colourProd_rename_mul (φ : S → MvPolynomial ι K →ₗ[K] MvPolynomial τ K) (x : S)
    {q : MvPolynomial ι K} {q' : MvPolynomial τ K} (h : ∀ g, φ x (q * g) = q' * φ x g)
    (f : MvPolynomial (S × ι) K) :
    colourProd φ (rename (Prod.mk x) q * f) = q' * colourProd φ f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add p p' hp hp' => rw [mul_add, map_add, hp, hp', map_add, mul_add]
  | monomial e r =>
    conv_lhs => rw [q.as_sum, map_sum, sum_mul, map_sum]
    have hx : ∀ u : ι →₀ ℕ, colourPart (u.mapDomain (Prod.mk x) + e) x = u + colourPart e x :=
      fun u => Finsupp.ext fun a => by
        simp [colourPart, Finsupp.mapDomain_apply (Prod.mk_right_injective x)]
    have hy : ∀ (u : ι →₀ ℕ) y, y ≠ x →
        colourPart (u.mapDomain (Prod.mk x) + e) y = colourPart e y := fun u y hy =>
      Finsupp.ext fun a => by
        simp [colourPart, Finsupp.mapDomain_of_notMem_range (f := Prod.mk x) u (y, a) (by
          rintro ⟨b, hb⟩; exact hy (congrArg Prod.fst hb).symm)]
    have hterm : ∀ u, colourProd φ (rename (Prod.mk x) (monomial u (q.coeff u)) * monomial e r) =
        r • (φ x (monomial u (q.coeff u) * monomial (colourPart e x) 1) *
          ∏ y ∈ univ.erase x, φ y (monomial (colourPart e y) 1)) := fun u => by
      rw [rename_monomial, monomial_mul, colourProd_monomial, ← mul_prod_erase _ _ (mem_univ x), hx,
        prod_congr rfl fun y hy' => by rw [hy u y (ne_of_mem_erase hy')]]
      have hm : monomial u (q.coeff u) * monomial (colourPart e x) 1 =
          q.coeff u • monomial (u + colourPart e x) (1 : K) := by
        rw [monomial_mul, smul_monomial, smul_eq_mul]
      rw [hm, map_smul, smul_mul_assoc, smul_smul, mul_comm (q.coeff u) r]
    rw [sum_congr rfl fun u _ => hterm u, ← smul_sum, ← sum_mul, ← map_sum, ← sum_mul, ← as_sum, h,
      colourProd_monomial, ← mul_prod_erase _ _ (mem_univ x), mul_smul_comm, mul_assoc]

end MvPolynomial

namespace SlTrace

open MvPolynomial

variable {n : ℕ} {ι : Type*} [Fintype ι] (E : ι → Matrix (Fin n) (Fin n) ℂ)
variable (S : Type*) [Fintype S] [DecidableEq S]

/-- The products of the orbit averages over the colours. -/
def orbitColours : MvPolynomial (S × ι) ℂ →ₗ[ℂ] MvPolynomial (S × Fin (n - 1)) ℂ :=
  colourProd fun x => (cartanPullback x).toLinearMap ∘ₗ orbitPolynomial E

/-- The products of the traces over the colours. -/
def traceColours : MvPolynomial (S × ι) ℂ →ₗ[ℂ] MvPolynomial (S × Fin (n - 1)) ℂ :=
  colourProd fun x => (cartanPullback x).toLinearMap ∘ₗ tracePolynomial E

/-- The orbit averages on a monomial. -/
theorem orbitColours_monomial (e : S × ι →₀ ℕ) (r : ℂ) :
    orbitColours E S (monomial e r) =
      r • ∏ x, cartanPullback x (orbitPolynomial E (monomial (colourPart e x) 1)) :=
  colourProd_monomial _ e r

/-- The traces on a monomial. -/
theorem traceColours_monomial (e : S × ι →₀ ℕ) (r : ℂ) :
    traceColours E S (monomial e r) =
      r • ∏ x, cartanPullback x (tracePolynomial E (monomial (colourPart e x) 1)) :=
  colourProd_monomial _ e r

omit [Fintype ι] in
/-- The squared length of the traceless part in orthogonal coordinates. -/
theorem cartanPullback_sum_sq_sub (x : S) :
    cartanPullback x ((∑ i : Fin n, X i ^ 2) - C (n : ℂ)⁻¹ * (∑ i, X i) ^ 2) =
      ∑ j : Fin (n - 1), C ((((j : ℕ) + 1) * ((j : ℕ) + 2) : ℕ) : ℂ) * X (x, j) ^ 2 := by
  have hX : ∀ i : Fin n, cartanPullback x (X i) =
      ∑ j : Fin (n - 1), C (cartanVector ℂ i j) * X (x, j) := fun i => by
    rw [cartanPullback, linearSubstitution, aeval_X, Fintype.sum_prod_type,
      sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
    simp
  refine MvPolynomial.funext fun t => ?_
  simp only [map_sub, map_sum, map_pow, map_mul, hX, eval_C, eval_X, MvPolynomial.algHom_C]
  have h0 : ∑ i : Fin n, ∑ j, cartanVector ℂ i j * t (x, j) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← sum_mul]
    have h : ∑ i : Fin n, cartanVector ℂ i j = 0 := by
      rw [show ∑ i : Fin n, cartanVector ℂ i j = ∑ i ∈ range n,
        (if i ≤ (j : ℕ) then (1 : ℂ) else if i = (j : ℕ) + 1 then -(((j : ℕ) : ℂ) + 1) else 0) from
        Fin.sum_univ_eq_sum_range
          (fun i => if i ≤ (j : ℕ) then (1 : ℂ) else if i = (j : ℕ) + 1 then
            -(((j : ℕ) : ℂ) + 1) else 0) n]
      have hj := j.isLt
      rw [← sum_range_add_sum_Ico _ (show (j : ℕ) + 2 ≤ n by omega), sum_range_succ,
        sum_congr rfl fun i hi => if_pos (by simp only [mem_range] at hi; omega),
        if_neg (by omega), if_pos rfl, sum_eq_zero (s := Ico _ _) fun i hi => by
          simp only [mem_Ico] at hi
          rw [if_neg (by omega), if_neg (by omega)]]
      simp
    rw [h, zero_mul]
  rw [h0, zero_pow two_ne_zero, mul_zero, sub_zero]
  have h := sum_sq_cartanCombination (n := n) (K := ℂ) fun j => t (x, j)
  simp only [mul_comm (t (x, _))] at h
  rw [h]
  exact sum_congr rfl fun j _ => by ring

/-- **The strut rule in several colours.** -/
theorem orbitColours_sum_sq_mul [DecidableEq ι]
    (hE : ∀ i j k l, ∑ a, E a i j * E a k l =
      (if i = l ∧ j = k then 1 else 0) - if i = j ∧ k = l then (n : ℂ)⁻¹ else 0)
    (w : S → ℂ) (f : MvPolynomial (S × ι) ℂ) :
    orbitColours E S ((∑ x, C (w x) * ∑ a, X (x, a) ^ 2) * f) =
      (∑ p : S × Fin (n - 1),
          C (w p.1 * ((((p.2 : ℕ) + 1) * ((p.2 : ℕ) + 2) : ℕ) : ℂ)) * X p ^ 2) *
        orbitColours E S f := by
  rw [sum_mul, map_sum, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  have h : (C (w x) * ∑ a, X (x, a) ^ 2 : MvPolynomial (S × ι) ℂ) =
      rename (Prod.mk x) (C (w x) * ∑ a, X a ^ 2) := by
    simp
  rw [h, orbitColours, colourProd_rename_mul _ x
    (q' := C (w x) * cartanPullback x ((∑ i, X i ^ 2) - C (n : ℂ)⁻¹ * (∑ i, X i) ^ 2)) fun g => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, mul_assoc, ← smul_eq_C_mul, map_smul,
        orbitPolynomial_sum_sq_mul E hE, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
        map_smul, map_mul, smul_eq_C_mul, mul_assoc],
    cartanPullback_sum_sq_sub, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← map_mul]

omit [Fintype ι] in
/-- A pullback keeps a degree. -/
theorem isHomogeneous_cartanPullback {P : MvPolynomial (Fin n) ℂ} {k : ℕ} (hP : P.IsHomogeneous k)
    (x : S) : (cartanPullback x P).IsHomogeneous k := by
  have h := hP.aeval (fun i : Fin n => ∑ p : S × Fin (n - 1),
      C (if p.1 = x then cartanVector ℂ i p.2 else 0) * X p) (n := 1) fun i =>
    IsHomogeneous.sum _ _ _ fun p _ => (isHomogeneous_X ℂ p).C_mul _
  rw [one_mul] at h
  exact h

/-- **The orbit averages raise the degree by the number of positive roots in every colour.** -/
theorem isHomogeneous_orbitColours (k : ℕ) (f : MvPolynomial (S × ι) ℂ) (hf : f.IsHomogeneous k) :
    (orbitColours E S f).IsHomogeneous (k + Fintype.card S * numPositiveRoots n) := by
  rw [f.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  rw [orbitColours_monomial, smul_eq_C_mul]
  refine IsHomogeneous.C_mul ?_ _
  have h := IsHomogeneous.prod univ _ _ fun x (_ : x ∈ univ) =>
    isHomogeneous_cartanPullback S (isHomogeneous_orbitPolynomial E (colourPart e x) 1) x
  rw [sum_add_distrib, sum_degree_colourPart, sum_const, card_univ, smul_eq_mul,
    show e.degree = k by rw [Finsupp.degree_eq_weight_one]; exact hf (mem_support_iff.1 he)] at h
  exact h

variable (n) in
/-- The symmetric operators of degree `i` on the weights of all colours. -/
def operatorPart (i : ℕ) : MvPolynomial (S × Fin (n - 1)) ℂ :=
  ∑ k ∈ piAntidiag (univ : Finset S) i, ∏ x, cartanOperator x (denominatorPart n (k x))

omit [Fintype ι] in
/-- The operators are homogeneous. -/
theorem isHomogeneous_operatorPart (i : ℕ) : (operatorPart n S i).IsHomogeneous i := by
  refine IsHomogeneous.sum _ _ _ fun k hk => ?_
  rw [mem_piAntidiag] at hk
  rw [← hk.1]
  refine IsHomogeneous.prod _ _ _ fun x _ => ?_
  have h := (isHomogeneous_denominatorPart n (k x)).aeval (fun i : Fin n => ∑ p : S × Fin (n - 1),
      C (if p.1 = x then cartanDual ℂ i p.2 else 0) * X p) (n := 1) fun i =>
    IsHomogeneous.sum _ _ _ fun p _ => (isHomogeneous_X ℂ p).C_mul _
  rw [one_mul] at h
  exact h

omit [Fintype ι] in
/-- The operator of degree zero is one. -/
theorem operatorPart_zero : operatorPart n S 0 = 1 := by
  rw [operatorPart, piAntidiag_zero, sum_singleton]
  exact prod_eq_one fun x _ => by rw [Pi.zero_apply, denominatorPart_zero, map_one]

omit [Fintype ι] in
/-- The operators of positive degree kill the Weyl denominator. -/
theorem diffOperator_operatorPart_weylDenominator {i : ℕ} (hi : i ≠ 0) :
    diffOperator (operatorPart n S i) (weylDenominator ℂ S n) = 0 := by
  rw [operatorPart, map_sum, LinearMap.sum_apply]
  refine sum_eq_zero fun k hk => ?_
  rw [mem_piAntidiag] at hk
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero (hk.1.trans_ne hi)
  exact diffOperator_prod_cartanOperator_weylDenominator _ k
    (fun x => isSymmetric_denominatorPart n (k x))
    (fun x => isHomogeneous_denominatorPart n (k x)) hx

omit [Fintype ι] in
/-- Operators in the variables of different colours act factor by factor. -/
theorem diffOperator_prod_cartanOperator_prod_cartanPullback (U : S → MvPolynomial (Fin n) ℂ)
    {P : S → MvPolynomial (Fin n) ℂ} (hP : ∀ x, diffOperator (∑ i, X i) (P x) = 0) :
    diffOperator (∏ x, cartanOperator x (U x)) (∏ x, cartanPullback x (P x)) =
      ∏ x, cartanPullback x (diffOperator (U x) (P x)) := by
  suffices h : ∀ s : Finset S, diffOperator (∏ x ∈ s, cartanOperator x (U x))
      (∏ x, cartanPullback x (P x)) =
        (∏ x ∈ s, cartanPullback x (diffOperator (U x) (P x))) *
          ∏ x ∈ univ \ s, cartanPullback x (P x) by simpa using h univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfree : ∀ (Q : S → MvPolynomial (Fin n) ℂ) (t : Finset S), a ∉ t →
        ∀ (i : Fin n) (p : S × Fin (n - 1)), (if p.1 = a then cartanDual ℂ i p.2 else 0) ≠ 0 →
          pderiv p (∏ x ∈ t, cartanPullback x (Q x)) = 0 := fun Q t hat i p hp => by
      have hp' : p.1 = a := by by_contra h; exact hp (if_neg h)
      refine prod_induction _ (fun r : MvPolynomial (S × Fin (n - 1)) ℂ => pderiv p r = 0)
        (fun r r' hr hr' => by rw [pderiv_mul, hr, hr']; simp) pderiv_one fun y hy => ?_
      rw [cartanPullback, pderiv_linearSubstitution]
      have hne : p.1 ≠ y := fun h => hat ((h.symm.trans hp') ▸ hy)
      simp [hne]
    rw [prod_insert ha, prod_insert ha, diffOperator_mul, ih,
      sdiff_insert, ← mul_prod_erase (univ \ s) _ (mem_sdiff.2 ⟨mem_univ a, ha⟩), mul_left_comm]
    rw [cartanOperator, diffOperator_linearSubstitution_mul]
    · rw [← cartanOperator, diffOperator_cartanOperator_cartanPullback a _ (hP a), mul_assoc]
    · intro i p hp
      rw [pderiv_mul, hfree _ _ ha i p hp, hfree _ _ (notMem_erase _ _) i p hp]
      simp

/-- **The orbit averages are the traces under the operators.** -/
theorem orbitColours_eq_sum_diffOperator (hE : ∀ a, Matrix.trace (E a) = 0)
    (f : MvPolynomial (S × ι) ℂ) {D : ℕ} (hD : f.totalDegree < D) :
    orbitColours E S f =
      ∑ i ∈ range D, diffOperator (operatorPart n S i) (traceColours E S f) := by
  conv_lhs => rw [f.as_sum, map_sum]
  conv_rhs => enter [2, i]; rw [f.as_sum, map_sum, map_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  have hlt : e.degree < D := lt_of_le_of_lt (le_totalDegree he) hD
  have hsum := sum_degree_colourPart e
  simp only [orbitColours_monomial, traceColours_monomial, map_smul, ← smul_sum]
  congr 1
  rw [prod_congr rfl (g := fun x => ∑ i ∈ range D, cartanPullback x
      (diffOperator (denominatorPart n i) (tracePolynomial E (monomial (colourPart e x) 1))))
    fun x _ => by
      rw [orbitPolynomial_monomial_eq_sum_of_lt E (lt_of_le_of_lt
        ((single_le_sum (f := fun y => (colourPart e y).degree) (fun _ _ => Nat.zero_le _)
          (mem_univ x)).trans_eq hsum) hlt), map_sum],
    prod_univ_sum]
  simp only [operatorPart, map_sum, LinearMap.sum_apply,
    diffOperator_prod_cartanOperator_prod_cartanPullback S _
      fun x => diffOperator_sum_X_tracePolynomial E hE (monomial (colourPart e x) 1)]
  rw [← sum_biUnion fun i _ j _ hij => Finset.disjoint_left.2 fun k hk hk' => hij
    ((mem_piAntidiag.1 hk).1.symm.trans (mem_piAntidiag.1 hk').1)]
  refine (sum_subset (fun k hk => ?_) fun k hk hnot => ?_).symm
  · obtain ⟨i, hi, hk⟩ := mem_biUnion.1 hk
    rw [mem_range] at hi
    refine Fintype.mem_piFinset.2 fun x => mem_range.2 ?_
    have h1 : k x ≤ ∑ y, k y := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ x)
    have h2 : ∑ y, k y = i := (mem_piAntidiag.1 hk).1
    omega
  · have hbig : D ≤ ∑ x, k x := by
      by_contra hlt'
      exact hnot (mem_biUnion.2
        ⟨_, mem_range.2 (not_le.1 hlt'), mem_piAntidiag.2 ⟨rfl, fun _ _ => mem_univ _⟩⟩)
    obtain ⟨x, -, hx⟩ := exists_lt_of_sum_lt ((hsum.trans_lt hlt).trans_le hbig)
    exact prod_eq_zero (mem_univ x) (by
      rw [diffOperator_denominatorPart_tracePolynomial_monomial E hx, map_zero])

end SlTrace

end
