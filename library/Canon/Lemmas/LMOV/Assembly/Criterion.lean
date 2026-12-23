/-
When a function of `a` and `q` has a finite genus expansion.
-/
import Canon.Lemmas.LMOV.GenusSeries
import Canon.Lemmas.QuiverSeries.Fields
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# The criterion for a finite genus expansion

An element of `ℚ(a, q)` whose denominator is a product of factors `q ^ m - 1` and monomials, and
which is regular at every root of unity, is a Laurent polynomial.  If it is also unchanged by
`q ↦ -q` and by `q ↦ q⁻¹` it is a polynomial in `z²` and `a^(±1)`, where `z = q - q⁻¹`, with
coefficients in the ring of the coefficients of its numerator.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Criterion.exists_isBPSNumbers`: the genus expansion with rational coefficients;
* `LMOV.Criterion.exists_intCast_isBPSNumbers`: with integral coefficients.
-/

noncomputable section

open Homfly MvPolynomial

namespace LMOV.Criterion

/-- The monomial `a ^ i q ^ j`. -/
def mono (x : ℤ × ℤ) : AQField :=
  ((AQField.a ^ x.1 * AQField.q ^ x.2 : AQFieldˣ) : AQField)

/-- The polynomials in `a` and `q`. -/
abbrev toAQ : MvPolynomial (Fin 2) ℚ →+* AQField :=
  algebraMap (MvPolynomial (Fin 2) ℚ) AQField

/-- Monomials multiply by adding exponents. -/
theorem mono_add (x y : ℤ × ℤ) : mono (x + y) = mono x * mono y := by
  simp only [mono, ← Units.val_mul, Prod.fst_add, Prod.snd_add, zpow_add, mul_mul_mul_comm]

/-- The monomial with exponents zero. -/
theorem mono_zero : mono 0 = 1 := by simp [mono]

/-- The action of the rational numbers is multiplication. -/
theorem rat_smul_eq (c : ℚ) (x : AQField) : c • x = algebraMap ℚ AQField c * x :=
  ((algebra_compatible_smul (A := MvPolynomial (Fin 2) ℚ) (M := AQField) c x).trans
    (Algebra.smul_def (R := MvPolynomial (Fin 2) ℚ) (A := AQField) _ _)).trans
    (congrArg (· * x) (DFunLike.congr_fun (RingHom.ext_rat ((algebraMap _ AQField).comp
      (algebraMap ℚ (MvPolynomial (Fin 2) ℚ))) (algebraMap ℚ AQField)) c))

/-- The image of a constant. -/
theorem toAQ_C (c : ℚ) : toAQ (C c) = algebraMap ℚ AQField c :=
  DFunLike.congr_fun (RingHom.ext_rat (toAQ.comp C) (algebraMap ℚ AQField)) c

/-- The image of a monomial. -/
theorem toAQ_monomial (e : Fin 2 →₀ ℕ) (c : ℚ) :
    toAQ (monomial e c) = algebraMap ℚ AQField c * mono ((e 0 : ℤ), (e 1 : ℤ)) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, map_mul, toAQ_C, mono]
  simp [AQField.a, AQField.q, AQField.var]

/-- A combination of monomials with rational coefficients. -/
def laurent : (ℤ × ℤ →₀ ℚ) →ₗ[ℚ] AQField := Finsupp.linearCombination ℚ mono

/-- The monomials are independent. -/
theorem laurent_injective : Function.Injective laurent :=
  QuiverSeries.linearIndependent_monomial

/-- A combination as a sum. -/
theorem laurent_apply (c : ℤ × ℤ →₀ ℚ) :
    laurent c = c.sum fun x r => algebraMap ℚ AQField r * mono x := by
  rw [laurent, Finsupp.linearCombination_apply]
  exact Finsupp.sum_congr fun x _ => rat_smul_eq _ _

/-- A single term. -/
theorem laurent_single (x : ℤ × ℤ) (r : ℚ) :
    laurent (Finsupp.single x r) = algebraMap ℚ AQField r * mono x := by
  rw [laurent, Finsupp.linearCombination_single, rat_smul_eq]

/-! ### Denominators -/

/-- The product of the factors `q ^ m - 1`. -/
def denom (S : Multiset ℕ) : MvPolynomial (Fin 2) ℚ := (S.map fun m => X 1 ^ m - 1).prod

/-- The cyclotomic polynomial in `q`. -/
def cyclo (m : ℕ) : MvPolynomial (Fin 2) ℚ :=
  Polynomial.aeval (X 1) (Polynomial.cyclotomic m ℚ)

/-- The function `g` is a quotient of a polynomial with coefficients in `A` by a product of
monomials and factors `q ^ m - 1`. -/
def HasCyclotomicDenominators (A : Subring ℚ) (g : AQField) : Prop :=
  ∃ (S : Multiset ℕ) (p : MvPolynomial (Fin 2) ℚ) (x : ℤ × ℤ),
    (∀ m ∈ S, 0 < m) ∧ (∀ e, p.coeff e ∈ A) ∧ g * toAQ (denom S) = mono x * toAQ p

/-- The function `g` has a denominator that the `m`-th cyclotomic polynomial does not divide. -/
def IsRegular (g : AQField) (m : ℕ) : Prop :=
  ∃ p d : MvPolynomial (Fin 2) ℚ, ¬cyclo m ∣ d ∧ g * toAQ d = toAQ p

/-- The cyclotomic polynomial in `q` is prime. -/
theorem prime_cyclo {m : ℕ} (hm : 0 < m) : Prime (cyclo m) := by
  set u : Polynomial ℚ := Polynomial.cyclotomic m ℚ
  have hu : Prime u := (Polynomial.cyclotomic.irreducible_rat hm).prime
  refine (MulEquiv.prime_iff (finSuccEquiv ℚ 1)).1 ?_
  have h : finSuccEquiv ℚ 1 (cyclo m) =
      Polynomial.C ((uniqueAlgEquiv ℚ (Fin 1)).symm u) := by
    rw [cyclo, ← Polynomial.aeval_algHom_apply]
    have h1 : (finSuccEquiv ℚ 1) (X (1 : Fin 2)) = Polynomial.C (X (default : Fin 1)) :=
      finSuccEquiv_X_succ (R := ℚ) (n := 1) (j := (0 : Fin 1))
    rw [h1, Polynomial.aeval_def,
      show algebraMap ℚ (Polynomial (MvPolynomial (Fin 1) ℚ)) = Polynomial.C.comp MvPolynomial.C
        from RingHom.ext_rat _ _, ← Polynomial.hom_eval₂]
    rfl
  rw [h, Polynomial.prime_C_iff]
  exact (MulEquiv.prime_iff (uniqueAlgEquiv ℚ (Fin 1)).symm).2 hu

/-- A product of factors `q ^ m - 1` is a product of cyclotomic polynomials. -/
theorem denom_eq_prod_cyclo {S : Multiset ℕ} (hS : ∀ m ∈ S, 0 < m) :
    denom S = ((S.bind fun m => m.divisors.val).map cyclo).prod := by
  rw [denom, Multiset.map_bind, Multiset.prod_bind]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun m hm => ?_)
  have h := congrArg (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ))
    (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (hS m hm) ℚ)
  rw [map_prod, map_sub, map_pow, Polynomial.aeval_X, map_one] at h
  exact h.symm

/-- Regular factors are removed from a denominator. -/
theorem exists_toAQ_of_regular (T : Multiset ℕ) (hT : ∀ m ∈ T, 0 < m) (g : AQField)
    (hreg : ∀ m ∈ T, IsRegular g m) (p : MvPolynomial (Fin 2) ℚ)
    (h : g * toAQ (T.map cyclo).prod = toAQ p) : ∃ p', g = toAQ p' := by
  induction T using Multiset.induction_on generalizing p with
  | empty => exact ⟨p, by simpa using h⟩
  | cons m T ih =>
    have hinj : Function.Injective toAQ := IsFractionRing.injective _ _
    have hπ := prime_cyclo (hT m (Multiset.mem_cons_self _ _))
    obtain ⟨r, d, hd, hgd⟩ := hreg m (Multiset.mem_cons_self _ _)
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul] at h
    have heq : p * d = r * (cyclo m * (T.map cyclo).prod) := hinj (by
      rw [map_mul, map_mul, map_mul, ← h, ← hgd]
      ring)
    obtain ⟨p₁, hp₁⟩ : cyclo m ∣ p :=
      (hπ.dvd_or_dvd ⟨r * (T.map cyclo).prod, by rw [heq]; ring⟩).resolve_right hd
    refine ih (fun x hx => hT x (Multiset.mem_cons_of_mem hx))
      (fun x hx => hreg x (Multiset.mem_cons_of_mem hx)) p₁ ?_
    refine mul_left_cancel₀ ((map_ne_zero_iff _ hinj).2 hπ.ne_zero) ?_
    rw [← map_mul toAQ (cyclo m) p₁, ← hp₁, ← h]
    ring

/-- Division by `q ^ m - 1` keeps the ring of coefficients. -/
theorem coeff_mem_of_mul_X_pow_sub_one {A : Subring ℚ} {m : ℕ} (hm : 0 < m)
    {h : MvPolynomial (Fin 2) ℚ} (hh : ∀ e, ((X 1 ^ m - 1) * h).coeff e ∈ A)
    (e : Fin 2 →₀ ℕ) : h.coeff e ∈ A := by
  classical
  induction hk : e 1 using Nat.strong_induction_on generalizing e with
  | _ k ih =>
    have h' := hh e
    rw [sub_mul, one_mul, coeff_sub, X_pow_eq_monomial, coeff_monomial_mul', one_mul] at h'
    suffices h2 : (if Finsupp.single 1 m ≤ e then h.coeff (e - Finsupp.single 1 m) else 0) ∈ A by
      simpa using A.sub_mem h2 h'
    split_ifs with hle
    · refine ih _ ?_ _ rfl
      have h1 := hle 1
      simp only [Finsupp.single_eq_same] at h1
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · exact A.zero_mem

/-- Division by a product of factors `q ^ m - 1` keeps the ring of coefficients. -/
theorem coeff_mem_of_mul_denom {A : Subring ℚ} {S : Multiset ℕ} (hS : ∀ m ∈ S, 0 < m)
    {h : MvPolynomial (Fin 2) ℚ} (hh : ∀ e, (denom S * h).coeff e ∈ A) :
    ∀ e, h.coeff e ∈ A := by
  induction S using Multiset.induction_on generalizing h with
  | empty => simpa [denom] using hh
  | cons m S ih =>
    rw [denom, Multiset.map_cons, Multiset.prod_cons] at hh
    refine ih (fun x hx => hS x (Multiset.mem_cons_of_mem hx)) ?_
    refine coeff_mem_of_mul_X_pow_sub_one (hS m (Multiset.mem_cons_self _ _)) ?_
    simpa [denom, mul_assoc] using hh

/-- A monomial times a polynomial over the ring `A` has coefficients in `A`. -/
theorem coeff_monomial_mul_mem {A : Subring ℚ} (s : Fin 2 →₀ ℕ) {p : MvPolynomial (Fin 2) ℚ}
    (hp : ∀ e, p.coeff e ∈ A) (e : Fin 2 →₀ ℕ) : (monomial s 1 * p).coeff e ∈ A := by
  classical
  rw [coeff_monomial_mul', one_mul]
  split_ifs
  · exact hp _
  · exact A.zero_mem

/-- A regular function with cyclotomic denominators is a Laurent polynomial. -/
theorem exists_laurent {A : Subring ℚ} {g : AQField} (hden : HasCyclotomicDenominators A g)
    (hreg : ∀ m, 0 < m → IsRegular g m) :
    ∃ c : ℤ × ℤ →₀ ℚ, (∀ x, c x ∈ A) ∧ laurent c = g := by
  obtain ⟨S, p, x, hS, hp, h⟩ := hden
  set M : ℕ := x.1.natAbs + x.2.natAbs
  obtain ⟨s, hs⟩ : ∃ s : Fin 2 →₀ ℕ, ((s 0 : ℤ), (s 1 : ℤ)) = x + ((M : ℤ), (M : ℤ)) := by
    refine ⟨Finsupp.equivFunOnFinite.symm ![(x.1 + M).toNat, (x.2 + M).toNat], ?_⟩
    ext <;> simp <;> omega
  set g' : AQField := g * mono ((M : ℤ), (M : ℤ))
  have hg' : g' * toAQ (denom S) = toAQ (monomial s 1 * p) := by
    rw [map_mul, toAQ_monomial, hs, map_one, one_mul, mono_add,
      mul_right_comm g, h]
    ring
  have hreg' : ∀ m, 0 < m → IsRegular g' m := fun m hm => by
    obtain ⟨r, d, hd, hgd⟩ := hreg m hm
    refine ⟨monomial (Finsupp.equivFunOnFinite.symm ![M, M]) 1 * r, d, hd, ?_⟩
    rw [map_mul, ← hgd, toAQ_monomial, map_one, one_mul]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hT : ∀ m ∈ S.bind fun m => m.divisors.val, 0 < m := fun m hm => by
    obtain ⟨n, -, hn⟩ := Multiset.mem_bind.1 hm
    exact Nat.pos_of_mem_divisors hn
  have hg'' := hg'
  rw [denom_eq_prod_cyclo hS] at hg''
  obtain ⟨p', hp'⟩ := exists_toAQ_of_regular _ hT g' (fun m hm => hreg' m (hT m hm)) _ hg''
  have hpA : ∀ e, p'.coeff e ∈ A := by
    refine coeff_mem_of_mul_denom hS fun e => ?_
    have : denom S * p' = monomial s 1 * p := IsFractionRing.injective _ AQField (by
      rw [← hg', hp', ← map_mul, mul_comm])
    rw [this]
    exact coeff_monomial_mul_mem s hp e
  refine ⟨∑ e ∈ p'.support, Finsupp.single (((e 0 : ℤ), (e 1 : ℤ)) + (-(M : ℤ), -(M : ℤ)))
    (p'.coeff e), fun y => ?_, ?_⟩
  · rw [Finsupp.finsetSum_apply]
    refine A.sum_mem fun e _ => ?_
    rw [Finsupp.single_apply]
    split_ifs
    · exact hpA e
    · exact A.zero_mem
  · rw [map_sum]
    simp only [laurent_single, mono_add]
    rw [show g = g' * mono (-(M : ℤ), -(M : ℤ)) by
      simp only [g', mul_assoc, ← mono_add, Prod.mk_add_mk, add_neg_cancel, Prod.mk_zero_zero,
        mono_zero, mul_one], hp']
    conv_rhs => rw [as_sum p', map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by rw [toAQ_monomial, mul_assoc]

/-! ### The two symmetries -/

/-- A homomorphism of `ℚ(a, q)` fixes the rational numbers. -/
theorem map_algebraMap_rat (σ : AQField →+* AQField) (r : ℚ) :
    σ (algebraMap ℚ AQField r) = algebraMap ℚ AQField r :=
  DFunLike.congr_fun (RingHom.ext_rat (σ.comp (algebraMap ℚ AQField)) (algebraMap ℚ AQField)) r

/-- The image of a monomial. -/
theorem map_mono (σ : AQField →+* AQField) (x : ℤ × ℤ) :
    σ (mono x) = σ (AQField.a : AQField) ^ x.1 * σ (AQField.q : AQField) ^ x.2 := by
  rw [mono, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_mul,
    map_zpow₀, map_zpow₀]

/-- Invariance under `q ↦ -q` kills the odd exponents of `q`. -/
theorem eq_zero_of_odd {σ : AQField →+* AQField} (ha : σ (AQField.a : AQField) = AQField.a)
    (hq : σ (AQField.q : AQField) = -(AQField.q : AQField)) {c : ℤ × ℤ →₀ ℚ}
    (hc : σ (laurent c) = laurent c) {x : ℤ × ℤ} (hx : Odd x.2) : c x = 0 := by
  classical
  set c' : ℤ × ℤ →₀ ℚ := ∑ y ∈ c.support, Finsupp.single y ((-1) ^ y.2 * c y)
  have h : σ (laurent c) = laurent c' := by
    rw [laurent_apply, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [laurent_single, map_mul, map_algebraMap_rat, map_mono, ha, hq, map_mul, map_zpow₀,
      map_neg, map_one, neg_eq_neg_one_mul (AQField.q : AQField), mul_zpow, mono, Units.val_mul,
      Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
    ring
  have h' := DFunLike.congr_fun (laurent_injective (h.symm.trans hc)) x
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single x] at h'
  · rw [Finsupp.single_eq_same, hx.neg_one_zpow] at h'
    linarith
  · intro y _ hy
    rw [Finsupp.single_apply, if_neg hy]
  · intro hx'
    rw [Finsupp.notMem_support_iff.1 hx', mul_zero, Finsupp.single_zero, Finsupp.zero_apply]

/-- Invariance under `q ↦ q⁻¹` makes the coefficients symmetric. -/
theorem apply_neg_of_invariant {τ : AQField →+* AQField} (ha : τ (AQField.a : AQField) = AQField.a)
    (hq : τ (AQField.q : AQField) = ((AQField.q⁻¹ : AQFieldˣ) : AQField)) {c : ℤ × ℤ →₀ ℚ}
    (hc : τ (laurent c) = laurent c) (i j : ℤ) : c (i, -j) = c (i, j) := by
  set f : ℤ × ℤ → ℤ × ℤ := fun x => (x.1, -x.2)
  have hf : Function.Injective f := fun x y hxy => by
    simp only [f, Prod.mk.injEq, neg_inj] at hxy
    exact Prod.ext hxy.1 hxy.2
  have h : τ (laurent c) = laurent (c.mapDomain f) := by
    rw [laurent_apply, laurent_apply, Finsupp.sum_mapDomain_index (by simp)
      (by intros; rw [map_add, add_mul]), Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, map_algebraMap_rat, map_mono, ha, hq]
    simp only [f, mono, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val,
      inv_zpow']
  have h' := DFunLike.congr_fun (laurent_injective (h.symm.trans hc)) (i, -j)
  rw [show ((i, -j) : ℤ × ℤ) = f (i, j) from rfl, Finsupp.mapDomain_apply hf] at h'
  exact h'.symm

/-! ### Polynomials in `z²` and `a^(±1)` -/

/-- The sums of the terms `c z ^ (2 g) a ^ j` with `c` in `A`. -/
def genusGroup (A : Subring ℚ) : AddSubgroup AQField :=
  AddSubgroup.closure {x | ∃ c ∈ A, ∃ (g : ℕ) (j : ℤ),
    x = algebraMap ℚ AQField c * genusVariable ^ (2 * g) * ((AQField.a ^ j : AQFieldˣ) : AQField)}

/-- A term lies in the group. -/
theorem term_mem {A : Subring ℚ} {c : ℚ} (hc : c ∈ A) (g : ℕ) (j : ℤ) :
    algebraMap ℚ AQField c * genusVariable ^ (2 * g) * ((AQField.a ^ j : AQFieldˣ) : AQField) ∈
      genusGroup A :=
  AddSubgroup.subset_closure ⟨c, hc, g, j, rfl⟩

/-- The group is stable under multiplication by `z²`. -/
theorem sq_mul_mem {A : Subring ℚ} {x : AQField} (hx : x ∈ genusGroup A) :
    genusVariable ^ 2 * x ∈ genusGroup A := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨c, hc, g, j, rfl⟩ := hx
    have := term_mem hc (g + 1) j
    convert this using 1
    ring
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | neg x _ hx => rw [mul_neg]; exact neg_mem hx

/-- The monomial free of `q`. -/
theorem mono_fst (i : ℤ) : mono (i, 0) = ((AQField.a ^ i : AQFieldˣ) : AQField) := by
  simp [mono]

/-- The square of `z`. -/
theorem genusVariable_sq : genusVariable ^ 2 = mono (0, 2) + mono (0, -2) - 2 := by
  simp only [genusVariable, mono, zpow_zero, one_mul, Units.val_zpow_eq_zpow_val,
    Units.val_inv_eq_inv_val, zpow_neg]
  have := AQField.q.ne_zero
  field_simp
  ring

/-- The symmetric pairs of monomials. -/
theorem pair_mem {A : Subring ℚ} {c : ℚ} (hc : c ∈ A) (i : ℤ) :
    ∀ k : ℕ, algebraMap ℚ AQField c * (mono (i, 2 * (k : ℤ)) + mono (i, -(2 * (k : ℤ)))) ∈
      genusGroup A := by
  refine fun k => (?_ : _ ∧ algebraMap ℚ AQField c *
    (mono (i, 2 * ((k + 1 : ℕ) : ℤ)) + mono (i, -(2 * ((k + 1 : ℕ) : ℤ)))) ∈ genusGroup A).1
  induction k with
  | zero =>
    have h0 := term_mem (A.add_mem hc hc) 0 i
    have h1 := add_mem (term_mem hc 1 i) h0
    rw [map_add, mul_zero, pow_zero, mul_one, ← mono_fst] at h0
    constructor
    · convert h0 using 1
      norm_num
      ring
    · convert h1 using 1
      simp only [map_add, ← mono_fst, mul_zero, pow_zero, mul_one, genusVariable_sq]
      norm_num
      rw [show ((i, 2) : ℤ × ℤ) = (0, 2) + (i, 0) by simp, mono_add,
        show ((i, -2) : ℤ × ℤ) = (0, -2) + (i, 0) by simp, mono_add]
      ring
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h := sub_mem (add_mem (sq_mul_mem ih.2) (add_mem ih.2 ih.2)) ih.1
    convert h using 1
    rw [genusVariable_sq]
    have e1 : mono (0, 2) * mono (i, 2 * ((k + 1 : ℕ) : ℤ)) =
        mono (i, 2 * ((k + 1 + 1 : ℕ) : ℤ)) := by
      rw [← mono_add, Prod.mk_add_mk, zero_add]; push_cast; ring_nf
    have e2 : mono (0, 2) * mono (i, -(2 * ((k + 1 : ℕ) : ℤ))) = mono (i, -(2 * (k : ℤ))) := by
      rw [← mono_add, Prod.mk_add_mk, zero_add]; push_cast; ring_nf
    have e3 : mono (0, -2) * mono (i, 2 * ((k + 1 : ℕ) : ℤ)) = mono (i, 2 * (k : ℤ)) := by
      rw [← mono_add, Prod.mk_add_mk, zero_add]; push_cast; ring_nf
    have e4 : mono (0, -2) * mono (i, -(2 * ((k + 1 : ℕ) : ℤ))) =
        mono (i, -(2 * ((k + 1 + 1 : ℕ) : ℤ))) := by
      rw [← mono_add, Prod.mk_add_mk, zero_add]; push_cast; ring_nf
    linear_combination (-(algebraMap ℚ AQField c)) * e1 - algebraMap ℚ AQField c * e2 -
      algebraMap ℚ AQField c * e3 - algebraMap ℚ AQField c * e4

/-- Symmetric combinations with even exponents of `q` lie in the group. -/
theorem laurent_mem_genusGroup {A : Subring ℚ} (c : ℤ × ℤ →₀ ℚ) (hA : ∀ x, c x ∈ A)
    (hodd : ∀ x : ℤ × ℤ, Odd x.2 → c x = 0) (hsym : ∀ i j, c (i, -j) = c (i, j)) :
    laurent c ∈ genusGroup A := by
  classical
  induction hn : c.support.card using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    rcases c.support.eq_empty_or_nonempty with h0 | ⟨⟨i, j⟩, hx⟩
    · rw [Finsupp.support_eq_empty.1 h0, map_zero]
      exact zero_mem _
    have hne := Finsupp.mem_support_iff.1 hx
    obtain ⟨t, ht⟩ : Even j := Int.not_odd_iff_even.1 fun h => hne (hodd (i, j) h)
    set c' : ℤ × ℤ →₀ ℚ := (c.erase (i, j)).erase (i, -j)
    have hval : ∀ y, c' y = if y.1 = i ∧ (y.2 = j ∨ y.2 = -j) then 0 else c y := fun y => by
      obtain ⟨u, v⟩ := y
      simp only [c', Finsupp.erase_apply, Prod.mk.injEq]
      split_ifs <;> first | rfl | (exfalso; tauto)
    have hc' : laurent c' ∈ genusGroup A := by
      refine ih c'.support.card ?_ c' (fun y => ?_) (fun y hy => ?_) (fun u v => ?_) rfl
      · rw [← hn]
        refine Finset.card_lt_card ⟨fun y hy => ?_, fun hsub => ?_⟩
        · rw [Finsupp.mem_support_iff, hval] at hy
          rw [Finsupp.mem_support_iff]
          split_ifs at hy with hc
          · exact absurd rfl hy
          · exact hy
        · have := Finsupp.mem_support_iff.1 (hsub hx)
          rw [hval, if_pos ⟨rfl, Or.inl rfl⟩] at this
          exact this rfl
      · rw [hval]; split_ifs; exacts [A.zero_mem, hA y]
      · rw [hval]; split_ifs; exacts [rfl, hodd y hy]
      · have hiff : ((u, -v) : ℤ × ℤ).1 = i ∧ (-v = j ∨ -v = -j) ↔ u = i ∧ (v = j ∨ v = -j) := by
          simp only; omega
        rw [hval, hval]
        simp only [hiff, hsym u v]
    rcases eq_or_ne j 0 with rfl | hj
    · have hc : c = c' + Finsupp.single (i, 0) (c (i, 0)) := Finsupp.ext fun y => by
        obtain ⟨u, v⟩ := y
        rw [Finsupp.add_apply, hval, Finsupp.single_apply]
        by_cases hy : u = i ∧ v = 0
        · obtain ⟨rfl, rfl⟩ := hy; simp
        · rw [if_neg (by simpa using hy), if_neg (by simp only [Prod.mk.injEq]; tauto), add_zero]
      rw [hc, map_add, laurent_single, mono_fst]
      have := term_mem (hA (i, 0)) 0 i
      rw [mul_zero, pow_zero, mul_one] at this
      exact add_mem hc' this
    · have hc : c = c' + (Finsupp.single (i, j) (c (i, j)) +
          Finsupp.single (i, -j) (c (i, j))) := Finsupp.ext fun y => by
        obtain ⟨u, v⟩ := y
        rw [Finsupp.add_apply, Finsupp.add_apply, hval, Finsupp.single_apply, Finsupp.single_apply]
        simp only [Prod.mk.injEq]
        by_cases hy : u = i ∧ (v = j ∨ v = -j)
        · rw [if_pos hy]
          obtain ⟨rfl, rfl | rfl⟩ := hy
          · rw [if_pos ⟨rfl, rfl⟩, if_neg (by omega)]; ring
          · rw [if_neg (by omega), if_pos ⟨rfl, rfl⟩, hsym u j]; ring
        · rw [if_neg hy, if_neg (by tauto), if_neg (by tauto)]; ring
      rw [hc, map_add, map_add, laurent_single, laurent_single, ← mul_add]
      refine add_mem hc' ?_
      have hp := pair_mem (hA (i, j)) i t.natAbs
      rcases Int.natAbs_eq t with h | h
      · rw [show j = 2 * (t.natAbs : ℤ) by omega] at hp ⊢
        exact hp
      · have e : j = -(2 * (t.natAbs : ℤ)) := by omega
        rw [e] at hp
        rw [e, neg_neg, add_comm (mono (i, -(2 * (t.natAbs : ℤ))))]
        exact hp

/-- The expansion of an element of the group. -/
theorem exists_sum_of_mem {A : Subring ℚ} {x : AQField} (hx : x ∈ genusGroup A) :
    ∃ N : ℕ × ℤ →₀ ℚ, (∀ y, N y ∈ A) ∧ x = N.sum fun gj c =>
      algebraMap ℚ AQField c * genusVariable ^ (2 * gj.1) *
        ((AQField.a ^ gj.2 : AQFieldˣ) : AQField) := by
  classical
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨c, hc, g, j, rfl⟩ := hx
    refine ⟨Finsupp.single (g, j) c, fun y => ?_, by rw [Finsupp.sum_single_index (by simp)]⟩
    rw [Finsupp.single_apply]
    split_ifs
    exacts [hc, A.zero_mem]
  | zero => exact ⟨0, fun y => A.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hN, rfl⟩ := hx
    obtain ⟨N', hN', rfl⟩ := hy
    exact ⟨N + N', fun y => A.add_mem (hN y) (hN' y),
      (Finsupp.sum_add_index' (by simp) (by intros; rw [map_add, add_mul, add_mul])).symm⟩
  | neg x _ hx =>
    obtain ⟨N, hN, rfl⟩ := hx
    refine ⟨-N, fun y => A.neg_mem (hN y), ?_⟩
    rw [Finsupp.sum_neg_index (by simp), Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by rw [map_neg, neg_mul, neg_mul]

/-- **The criterion.**  A function `P` such that `g = z² P` has cyclotomic denominators over `A`,
is regular at every root of unity and has the two symmetries has BPS numbers in `A`. -/
theorem exists_isBPSNumbers {A : Subring ℚ} {P : AQField} {σ τ : AQField →+* AQField}
    (hσa : σ (AQField.a : AQField) = AQField.a)
    (hσq : σ (AQField.q : AQField) = -(AQField.q : AQField))
    (hτa : τ (AQField.a : AQField) = AQField.a)
    (hτq : τ (AQField.q : AQField) = ((AQField.q⁻¹ : AQFieldˣ) : AQField))
    (hσ : σ (P * genusVariable ^ 2) = P * genusVariable ^ 2)
    (hτ : τ (P * genusVariable ^ 2) = P * genusVariable ^ 2)
    (hden : HasCyclotomicDenominators A (P * genusVariable ^ 2))
    (hreg : ∀ m, 0 < m → IsRegular (P * genusVariable ^ 2) m) :
    ∃ N : ℕ × ℤ →₀ ℚ, (∀ y, N y ∈ A) ∧ IsBPSNumbers P N := by
  obtain ⟨c, hcA, hc⟩ := exists_laurent hden hreg
  rw [← hc] at hσ hτ
  obtain ⟨N, hN, hsum⟩ := exists_sum_of_mem (laurent_mem_genusGroup c hcA
    (fun x hx => eq_zero_of_odd hσa hσq hσ hx) (apply_neg_of_invariant hτa hτq hτ))
  exact ⟨N, hN, isBPSNumbers_iff_sum.2 (hc.symm.trans hsum)⟩

/-- The criterion with integral coefficients. -/
theorem exists_intCast_isBPSNumbers {P : AQField} {σ τ : AQField →+* AQField}
    (hσa : σ (AQField.a : AQField) = AQField.a)
    (hσq : σ (AQField.q : AQField) = -(AQField.q : AQField))
    (hτa : τ (AQField.a : AQField) = AQField.a)
    (hτq : τ (AQField.q : AQField) = ((AQField.q⁻¹ : AQFieldˣ) : AQField))
    (hσ : σ (P * genusVariable ^ 2) = P * genusVariable ^ 2)
    (hτ : τ (P * genusVariable ^ 2) = P * genusVariable ^ 2)
    (hden : HasCyclotomicDenominators (Int.castRingHom ℚ).range (P * genusVariable ^ 2))
    (hreg : ∀ m, 0 < m → IsRegular (P * genusVariable ^ 2) m) :
    ∃ N : ℕ × ℤ →₀ ℤ, IsBPSNumbers P (N.mapRange Int.cast Int.cast_zero) := by
  obtain ⟨N, hN, h⟩ := exists_isBPSNumbers hσa hσq hτa hτq hσ hτ hden hreg
  refine ⟨N.mapRange Rat.num Rat.num_zero, ?_⟩
  convert h using 1
  ext y
  obtain ⟨n, hn⟩ := hN y
  simp [Finsupp.mapRange_apply, ← hn]

end LMOV.Criterion
