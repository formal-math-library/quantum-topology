/-
The limit `q → 1` of rational functions in `a` and `q`.
-/
import Canon.Homfly.TwoVariableField
import Canon.Lemmas.FurtherTheory.LMOVSeries
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic.LinearCombination

/-!
# The limit `q → 1` in `ℚ(a, q)`

* `FurtherTheory.LMOVLimit.HasLimitAtOne x y`: `x ∈ ℚ(a, q)` has no pole along `q = 1` and takes
  the value `y ∈ ℚ(a)` there;
* sums, products, inverses and exponentials of power series keep these limits;
* the logarithm of `(1 - u x ^ r) ^ c`;
* the limit of `P(q x) / P(x)` for a series `P = exp (∑ f_r(a ^ n, q ^ n) x ^ (n r) / n)` with
  `(q - q⁻¹) f_r` Laurent polynomials.
-/

noncomputable section

namespace FurtherTheory.LMOVLimit

open Homfly MvPolynomial

/-- The value of a polynomial in `a` and `q` at `q = 1`. -/
def evalAtOne : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] RatFunc ℚ := aeval ![RatFunc.X, 1]

/-- The element `x` of `ℚ(a, q)` has the limit `y ∈ ℚ(a)` as `q → 1`: it can be written `p / d`
with polynomials such that `d` is not zero at `q = 1`, and `y` is `p / d` there. -/
def HasLimitAtOne (x : AQField) (y : RatFunc ℚ) : Prop :=
  ∃ p d : MvPolynomial (Fin 2) ℚ, evalAtOne d ≠ 0 ∧
    x * algebraMap (MvPolynomial (Fin 2) ℚ) AQField d = algebraMap _ AQField p ∧
    y * evalAtOne d = evalAtOne p

variable {x x' : AQField} {y y' : RatFunc ℚ}

/-- A limit is unique. -/
theorem HasLimitAtOne.unique (h : HasLimitAtOne x y) (h' : HasLimitAtOne x y') : y = y' := by
  obtain ⟨p, d, hd, hx, hy⟩ := h
  obtain ⟨p', d', hd', hx', hy'⟩ := h'
  have e : p * d' = p' * d := IsFractionRing.injective _ AQField (by
    rw [map_mul, map_mul, ← hx, ← hx']; ring)
  have e' := congrArg evalAtOne e
  rw [map_mul, map_mul, ← hy, ← hy'] at e'
  exact mul_right_cancel₀ (mul_ne_zero hd hd') (by linear_combination e')

/-- A polynomial takes its value. -/
theorem hasLimitAtOne_algebraMap (p : MvPolynomial (Fin 2) ℚ) :
    HasLimitAtOne (algebraMap _ AQField p) (evalAtOne p) :=
  ⟨p, 1, by simp, by simp, by simp⟩

/-- A rational number is its own limit. -/
theorem hasLimitAtOne_ratCast (c : ℚ) : HasLimitAtOne (c : AQField) (c : RatFunc ℚ) := by
  have h := hasLimitAtOne_algebraMap (C c)
  have e1 : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (C c) = (c : AQField) :=
    eq_ratCast ((algebraMap (MvPolynomial (Fin 2) ℚ) AQField).comp MvPolynomial.C) c
  have e2 : evalAtOne (C c) = (c : RatFunc ℚ) :=
    eq_ratCast (evalAtOne.toRingHom.comp MvPolynomial.C) c
  rwa [e1, e2] at h

/-- A natural number is its own limit. -/
theorem hasLimitAtOne_natCast (n : ℕ) : HasLimitAtOne (n : AQField) (n : RatFunc ℚ) := by
  simpa using hasLimitAtOne_ratCast (n : ℚ)

/-- The limit of `a` is `a`. -/
theorem hasLimitAtOne_a : HasLimitAtOne (AQField.a : AQField) RatFunc.X := by
  simpa [AQField.a, AQField.var, evalAtOne] using hasLimitAtOne_algebraMap (X 0)

/-- The limit of `q` is one. -/
theorem hasLimitAtOne_q : HasLimitAtOne (AQField.q : AQField) 1 := by
  simpa [AQField.q, AQField.var, evalAtOne] using hasLimitAtOne_algebraMap (X 1)

/-- The limit of a sum. -/
theorem HasLimitAtOne.add (h : HasLimitAtOne x y) (h' : HasLimitAtOne x' y') :
    HasLimitAtOne (x + x') (y + y') := by
  obtain ⟨p, d, hd, hx, hy⟩ := h
  obtain ⟨p', d', hd', hx', hy'⟩ := h'
  refine ⟨p * d' + p' * d, d * d', by rw [map_mul]; exact mul_ne_zero hd hd', ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_mul, ← hx, ← hx']; ring
  · rw [map_add, map_mul, map_mul, map_mul, ← hy, ← hy']; ring

/-- The limit of a product. -/
theorem HasLimitAtOne.mul (h : HasLimitAtOne x y) (h' : HasLimitAtOne x' y') :
    HasLimitAtOne (x * x') (y * y') := by
  obtain ⟨p, d, hd, hx, hy⟩ := h
  obtain ⟨p', d', hd', hx', hy'⟩ := h'
  refine ⟨p * p', d * d', by rw [map_mul]; exact mul_ne_zero hd hd', ?_, ?_⟩
  · rw [map_mul, map_mul, ← hx, ← hx']; ring
  · rw [map_mul, map_mul, ← hy, ← hy']; ring

/-- An element with a nonzero limit is not zero. -/
theorem HasLimitAtOne.ne_zero (h : HasLimitAtOne x y) (hy : y ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact hy (h.unique (by simpa using hasLimitAtOne_ratCast 0))

/-- The limit of an inverse. -/
theorem HasLimitAtOne.inv (h : HasLimitAtOne x y) (hy : y ≠ 0) : HasLimitAtOne x⁻¹ y⁻¹ := by
  have hx0 := h.ne_zero hy
  obtain ⟨p, d, hd, hx, he⟩ := h
  refine ⟨d, p, by rw [← he]; exact mul_ne_zero hy hd, ?_, ?_⟩
  · rw [← hx, inv_mul_cancel_left₀ hx0]
  · rw [← he, inv_mul_cancel_left₀ hy]

/-- The limit of a power. -/
theorem HasLimitAtOne.pow (h : HasLimitAtOne x y) (n : ℕ) : HasLimitAtOne (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using hasLimitAtOne_natCast 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

/-- The limit of an integral power. -/
theorem HasLimitAtOne.zpow (h : HasLimitAtOne x y) (hy : y ≠ 0) :
    ∀ n : ℤ, HasLimitAtOne (x ^ n) (y ^ n)
  | Int.ofNat n => by simpa using h.pow n
  | Int.negSucc n => by simpa using (h.pow (n + 1)).inv (pow_ne_zero _ hy)

/-- The limit of a finite sum. -/
theorem hasLimitAtOne_sum {ι : Type*} (s : Finset ι) {g : ι → AQField} {g' : ι → RatFunc ℚ}
    (h : ∀ i ∈ s, HasLimitAtOne (g i) (g' i)) :
    HasLimitAtOne (∑ i ∈ s, g i) (∑ i ∈ s, g' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasLimitAtOne_ratCast 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The coefficients of an exponential have the limits of those of the exponential of the
limits. -/
theorem hasLimitAtOne_coeff_exp_subst {S : PowerSeries AQField} {U : PowerSeries (RatFunc ℚ)}
    (hS : PowerSeries.constantCoeff S = 0) (hU : PowerSeries.constantCoeff U = 0)
    (h : ∀ m, HasLimitAtOne (PowerSeries.coeff m S) (PowerSeries.coeff m U)) (n : ℕ) :
    HasLimitAtOne (PowerSeries.coeff n ((PowerSeries.exp AQField).subst S))
      (PowerSeries.coeff n ((PowerSeries.exp (RatFunc ℚ)).subst U)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simpa [KnotsQuivers.constantCoeff_exp_subst hS, KnotsQuivers.constantCoeff_exp_subst hU]
        using hasLimitAtOne_natCast 1
    rw [LMOVSeries.coeff_succ_exp_subst hS, LMOVSeries.coeff_succ_exp_subst hU]
    refine HasLimitAtOne.mul ?_ (hasLimitAtOne_sum _ fun k hk => ?_)
    · simpa using hasLimitAtOne_ratCast ((n : ℚ) + 1)⁻¹
    · have hk' := Finset.mem_range.1 hk
      refine (ih k (by omega)).mul ((h _).mul ?_)
      simpa using hasLimitAtOne_natCast (n - k + 1)

section Binomial

variable {F : Type*} [Field F] [CharZero F]

/-- The exponent of `(1 - u x ^ r) ^ c`: `-c u ^ s / s` at `x ^ (r s)`. -/
def powOneSubLog (c : ℚ) (r : ℕ) (u : F) : PowerSeries F :=
  PowerSeries.mk fun m => if r ∣ m then -(c : F) * u ^ (m / r) / (m / r : ℕ) else 0

/-- The exponent has no constant term. -/
theorem constantCoeff_powOneSubLog (c : ℚ) (r : ℕ) (u : F) :
    PowerSeries.constantCoeff (powOneSubLog c r u) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [powOneSubLog]

/-- The binomial series `(1 + x) ^ c` is the exponential of `c log (1 + x)`. -/
theorem binomialSeries_eq_exp_subst (c : ℚ) :
    PowerSeries.binomialSeries F c = (PowerSeries.exp F).subst
      (PowerSeries.mk fun n => -(c : F) * (-1) ^ n / n) := by
  set g : PowerSeries F := PowerSeries.mk fun n => -(c : F) * (-1) ^ n / n with hg
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hg]; simp
  refine KnotsQuivers.eq_of_derivative_eq_mul ?_ (KnotsQuivers.derivative_exp_subst hg0) (by simp)
    (KnotsQuivers.constantCoeff_exp_subst hg0)
  have hd : ∀ k, PowerSeries.coeff k (PowerSeries.derivative F g) = (c : F) * (-1) ^ k :=
    fun k => by
      rw [PowerSeries.coeff_derivative, hg, PowerSeries.coeff_mk, pow_succ]
      push_cast
      rw [div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero k)]
      ring
  have hg1 : PowerSeries.derivative F g * (1 + PowerSeries.X) = PowerSeries.C (c : F) := by
    ext n
    rcases n with _ | n
    · simpa using hd 0
    · rw [mul_add, mul_one, map_add, PowerSeries.coeff_succ_mul_X, hd, hd, PowerSeries.coeff_C,
        if_neg (Nat.succ_ne_zero n), pow_succ]
      ring
  have hchoose : ∀ k, Ring.choose c (k + 1) * ((k : ℚ) + 1) = Ring.choose c k * (c - k) := by
    intro k
    have hk := Nat.factorial_ne_zero k
    rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
      Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
      Nat.factorial_succ]
    simp only [smul_eq_mul, pow_one, pow_zero, nsmul_eq_mul, mul_one]
    push_cast
    field_simp
  have hB1 : PowerSeries.derivative F (PowerSeries.binomialSeries F c) * (1 + PowerSeries.X) =
      PowerSeries.binomialSeries F c * PowerSeries.C (c : F) := by
    ext n
    rcases n with _ | n
    · have h := hchoose 0
      simp at h
      rw [mul_add, mul_one, map_add, PowerSeries.coeff_zero_mul_X, PowerSeries.coeff_mul_C,
        PowerSeries.coeff_derivative, PowerSeries.binomialSeries_coeff,
        PowerSeries.binomialSeries_coeff]
      simp [Rat.smul_def]
    · rw [mul_add, mul_one, map_add, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C,
        PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
      simp only [PowerSeries.binomialSeries_coeff, Rat.smul_def, mul_one]
      have h := congrArg (fun x : ℚ => (x : F)) (hchoose (n + 1))
      push_cast at h ⊢
      linear_combination h
  have hne : (1 + PowerSeries.X : PowerSeries F) ≠ 0 := fun h => by
    simpa using congrArg PowerSeries.constantCoeff h
  refine mul_right_cancel₀ hne ?_
  rw [hB1, mul_assoc, hg1]

/-- The series `(1 - u x ^ r) ^ c` is the exponential of its exponent. -/
theorem binomialSeries_subst_monomial (c : ℚ) {r : ℕ} (hr : r ≠ 0) (u : F) :
    (PowerSeries.binomialSeries F c).subst (-PowerSeries.monomial r u) =
      (PowerSeries.exp F).subst (powOneSubLog c r u) := by
  have h0 : PowerSeries.constantCoeff (-PowerSeries.monomial r u) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_neg, PowerSeries.coeff_monomial,
      if_neg (Ne.symm hr), neg_zero]
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' h0
  set g : PowerSeries F := PowerSeries.mk fun n => -(c : F) * (-1) ^ n / n with hg
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hg]; simp
  rw [binomialSeries_eq_exp_subst, ← hg,
    PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' hg0) hsub]
  congr 1
  ext m
  rw [PowerSeries.coeff_subst' hsub, ← map_neg, powOneSubLog, PowerSeries.coeff_mk]
  simp only [PowerSeries.monomial_pow, PowerSeries.coeff_monomial, hg, PowerSeries.coeff_mk,
    smul_eq_mul]
  split_ifs with hm
  · obtain ⟨k, rfl⟩ := hm
    rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hr), finsum_eq_single _ k fun j hj => by
      rw [if_neg fun h => hj (mul_right_cancel₀ hr (by rw [← h]; ring)), mul_zero],
      if_pos (mul_comm r k), div_mul_eq_mul_div, mul_assoc, ← mul_pow, neg_one_mul, neg_neg]
  · exact finsum_eq_zero_of_forall_eq_zero fun k => by
      rw [if_neg fun h => hm ⟨k, h.trans (mul_comm k r)⟩, mul_zero]

end Binomial

/-- In `ℚ(a)` the binomial series is that of the field's own action of `ℚ`. -/
theorem binomialSeries_ratFunc (c : ℚ) : PowerSeries.binomialSeries (RatFunc ℚ) c =
    PowerSeries.mk fun n => ((Ring.choose c n : ℚ) : RatFunc ℚ) := by
  ext n
  simp only [PowerSeries.binomialSeries, PowerSeries.coeff_mk]
  rw [RatFunc.smul_eq_C_mul, mul_one]
  exact eq_ratCast RatFunc.C _

/-- The operation `ψ_s` raises `a` and `q` to the power `s`. -/
theorem adams_var {s : ℕ} (hs : s ≠ 0) (i : Fin 2) :
    AQField.adams s (AQField.var i : AQField) = (AQField.var i : AQField) ^ s := by
  rw [AQField.adams, dif_pos (Nat.pos_of_ne_zero hs)]
  simp [AQField.powVars, AQField.var, IsFractionRing.map, IsLocalization.map_eq]

/-- No positive power of `q` is one. -/
theorem q_pow_ne_one {n : ℕ} (hn : n ≠ 0) : (AQField.q : AQField) ^ n ≠ 1 := fun he => by
  have h : (X 1 ^ n : MvPolynomial (Fin 2) ℚ) = 1 :=
    IsFractionRing.injective _ AQField (by simpa [AQField.q, AQField.var] using he)
  simpa [hn] using congrArg (MvPolynomial.eval fun _ => (0 : ℚ)) h

/-- The action of `ℚ` is multiplication. -/
theorem smul_eq (c : ℚ) (x : AQField) : c • x = (c : AQField) * x := by
  rw [← smul_one_mul c x]
  congr 1
  exact eq_ratCast (RingHom.smulOneHom : ℚ →+* AQField) c

/-- As `q → 1`, `(q ^ (s r) - 1) ψ_s f` tends to `(r / 2) ∑ c a ^ (s i)` if
`f = (∑ c a ^ i q ^ j) / (q - q⁻¹)`. -/
theorem hasLimitAtOne_term {f : AQField} {N : ℤ × ℤ →₀ ℚ}
    (hf : f = (N.sum fun ij c => c • ((AQField.a ^ ij.1 * AQField.q ^ ij.2 : AQFieldˣ) : AQField)) /
      ((AQField.q : AQField) - (AQField.q : AQField)⁻¹)) {s : ℕ} (hs : s ≠ 0) (r : ℕ) :
    HasLimitAtOne (((AQField.q : AQField) ^ (s * r) - 1) * AQField.adams s f)
      ((r : RatFunc ℚ) / 2 *
        N.sum fun ij c => (c : RatFunc ℚ) * (RatFunc.X ^ ij.1) ^ s) := by
  set q : AQField := (AQField.q : AQField) with hq
  set a : AQField := (AQField.a : AQField) with ha
  have hu0 : q ^ s ≠ 0 := pow_ne_zero _ AQField.q.ne_zero
  have hu : HasLimitAtOne (q ^ s) 1 := by simpa using hasLimitAtOne_q.pow s
  have h2 : HasLimitAtOne (q ^ s + 1) (1 + 1) := hu.add (by simpa using hasLimitAtOne_natCast 1)
  have h2ne : ((1 : RatFunc ℚ) + 1) ≠ 0 := by norm_num
  have hu1 : q ^ s + 1 ≠ 0 := h2.ne_zero h2ne
  have hden : q ^ s - (q ^ s)⁻¹ ≠ 0 := fun h =>
    q_pow_ne_one (n := s * 2) (by positivity)
      (by rw [pow_mul]; linear_combination (q ^ s) * h + mul_inv_cancel₀ hu0)
  have e : (q ^ (s * r) - 1) * AQField.adams s f = q ^ s * (∑ k ∈ Finset.range r, (q ^ s) ^ k) *
      (q ^ s + 1)⁻¹ * N.sum fun ij c => (c : AQField) * ((a ^ ij.1) ^ s * (q ^ ij.2) ^ s) := by
    have hsum : AQField.adams s
        (N.sum fun ij c => c • ((AQField.a ^ ij.1 * AQField.q ^ ij.2 : AQFieldˣ) : AQField)) =
        N.sum fun ij c => (c : AQField) * ((a ^ ij.1) ^ s * (q ^ ij.2) ^ s) := by
      rw [map_finsuppSum]
      refine Finsupp.sum_congr fun ij _ => ?_
      rw [smul_eq, map_mul, map_ratCast, Units.val_mul, Units.val_zpow_eq_zpow_val,
        Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, map_zpow₀,
        show AQField.adams s (AQField.a : AQField) = _ from adams_var hs 0,
        show AQField.adams s (AQField.q : AQField) = _ from adams_var hs 1]
      simp only [← zpow_natCast, ← zpow_mul, mul_comm _ (s : ℤ)]
      rfl
    rw [hf, map_div₀, hsum, map_sub, map_inv₀,
      show AQField.adams s q = q ^ s from adams_var hs 1, pow_mul, ← geom_sum_mul]
    have hsub : q ^ s - 1 ≠ 0 := sub_ne_zero.2 (q_pow_ne_one hs)
    generalize q ^ s = u at hu0 hu1 hden hsub ⊢
    generalize ∑ k ∈ Finset.range r, u ^ k = G
    rw [show u - u⁻¹ = (u - 1) * (u + 1) / u by field_simp; ring]
    field_simp
  rw [e]
  have hG : HasLimitAtOne (∑ k ∈ Finset.range r, (q ^ s) ^ k) (r : RatFunc ℚ) := by
    simpa using hasLimitAtOne_sum (Finset.range r) fun k _ => hu.pow k
  have hN : HasLimitAtOne (N.sum fun ij c => (c : AQField) * ((a ^ ij.1) ^ s * (q ^ ij.2) ^ s))
      (N.sum fun ij c => (c : RatFunc ℚ) * (RatFunc.X ^ ij.1) ^ s) := by
    refine hasLimitAtOne_sum _ fun ij _ => (hasLimitAtOne_ratCast _).mul ?_
    simpa using ((hasLimitAtOne_a.zpow RatFunc.X_ne_zero ij.1).pow s).mul
      ((hasLimitAtOne_q.zpow one_ne_zero ij.2).pow s)
  convert ((hu.mul hG).mul (h2.inv h2ne)).mul hN using 1
  rw [one_mul, one_add_one_eq_two, div_eq_mul_inv]

/-- The exponentials of finitely many exponents multiply to that of their sum. -/
theorem prod_exp_subst {F κ : Type*} [Field F] [CharZero F] (t : Finset κ) (L : κ → PowerSeries F)
    (h : ∀ k, PowerSeries.constantCoeff (L k) = 0) :
    ∏ k ∈ t, (PowerSeries.exp F).subst (L k) = (PowerSeries.exp F).subst (∑ k ∈ t, L k) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact (KnotsQuivers.exp_subst_zero (σ := Unit)).symm
  | insert k t hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk, ih,
      KnotsQuivers.exp_subst_add (h k) (by simp [h])]

/-- The classical limit: if `P = exp (∑ f_r(a ^ n, q ^ n) x ^ (n r) / n)` and `(q - q⁻¹) f_r` is
the Laurent polynomial `∑ N_{r,i,j} a ^ i q ^ j`, then `P(q x) / P(x)` tends at `q → 1` to
`∏_{r,i} (1 - a ^ i x ^ r) ^ (-r b_{r,i} / 2)`, `b_{r,i} = ∑_j N_{r,i,j}`. -/
theorem hasLimitAtOne_ratio (f : ℕ → AQField) (N : ℕ → ℤ × ℤ →₀ ℚ)
    (hN : ∀ r, 1 ≤ r → f r = ((N r).sum fun ij c =>
      c • ((AQField.a ^ ij.1 * AQField.q ^ ij.2 : AQFieldˣ) : AQField)) /
      ((AQField.q : AQField) - (AQField.q : AQField)⁻¹)) (n : ℕ) :
    HasLimitAtOne
      (PowerSeries.coeff n
        (PowerSeries.rescale (AQField.q : AQField) ((PowerSeries.exp AQField).subst
            (KnotsQuivers.adamsSum AQField.adams (PowerSeries.mk f) : PowerSeries AQField)) *
          ((PowerSeries.exp AQField).subst
            (KnotsQuivers.adamsSum AQField.adams (PowerSeries.mk f) : PowerSeries AQField))⁻¹))
      (PowerSeries.coeff n (∏ r ∈ Finset.Icc 1 n, ∏ i ∈ (N r).support.image Prod.fst,
        (PowerSeries.binomialSeries (RatFunc ℚ)
            (-((r : ℚ) * ∑ ij ∈ (N r).support with ij.1 = i, N r ij) / 2)).subst
          (-PowerSeries.monomial r (RatFunc.X ^ i : RatFunc ℚ)))) := by
  set S : PowerSeries AQField := KnotsQuivers.adamsSum AQField.adams (PowerSeries.mk f) with hS
  have hS0 : PowerSeries.constantCoeff S = 0 := KnotsQuivers.constantCoeff_adamsSum _ _
  let T : PowerSeries AQField := PowerSeries.rescale (AQField.q : AQField) S - S
  let U : PowerSeries (RatFunc ℚ) := PowerSeries.mk fun m =>
    ∑ s ∈ Finset.Icc 1 m with s ∣ m, (s : RatFunc ℚ)⁻¹ * (((m / s : ℕ) : RatFunc ℚ) / 2 *
      (N (m / s)).sum fun ij c => (c : RatFunc ℚ) * (RatFunc.X ^ ij.1) ^ s)
  have hTU : ∀ m, HasLimitAtOne (PowerSeries.coeff m T) (PowerSeries.coeff m U) := by
    intro m
    simp only [T, U, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
    rw [← sub_one_mul, hS, KnotsQuivers.coeff_adamsSum, Finset.mul_sum]
    refine hasLimitAtOne_sum _ fun s hs => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs
    obtain ⟨t, rfl⟩ := hs.2
    rw [PowerSeries.coeff_mk, Nat.mul_div_cancel_left t (by omega), mul_left_comm]
    refine HasLimitAtOne.mul (by simpa using (hasLimitAtOne_natCast s).inv (by norm_cast; omega)) ?_
    exact hasLimitAtOne_term (hN t (Nat.one_le_iff_ne_zero.2 fun h => by simp [h] at hs; omega))
      (by omega) t
  have hT0 : PowerSeries.constantCoeff T = 0 := by
    simp only [T, map_sub, hS0, sub_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_rescale]
    simp [hS0]
  have hU0 : PowerSeries.constantCoeff U = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [U]
  rw [LMOVSeries.rescale_mul_inv _ hS0]
  convert hasLimitAtOne_coeff_exp_subst hT0 hU0 hTU n using 1
  have hprod : ∀ r ∈ Finset.Icc 1 n, ∏ i ∈ (N r).support.image Prod.fst,
      (PowerSeries.binomialSeries (RatFunc ℚ)
          (-((r : ℚ) * ∑ ij ∈ (N r).support with ij.1 = i, N r ij) / 2)).subst
        (-PowerSeries.monomial r (RatFunc.X ^ i : RatFunc ℚ)) =
      (PowerSeries.exp (RatFunc ℚ)).subst (∑ i ∈ (N r).support.image Prod.fst,
        powOneSubLog (-((r : ℚ) * ∑ ij ∈ (N r).support with ij.1 = i, N r ij) / 2) r
          (RatFunc.X ^ i : RatFunc ℚ)) := fun r hr => by
    have hr0 : r ≠ 0 := Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 hr).1
    rw [← prod_exp_subst _ _ fun i => constantCoeff_powOneSubLog _ _ _]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← binomialSeries_subst_monomial _ hr0, binomialSeries_ratFunc]
    congr 1
    ext k
    simp [Rat.smul_def]
  rw [Finset.prod_congr rfl hprod, prod_exp_subst _ _ fun r => by
    rw [map_sum]; exact Finset.sum_eq_zero fun i _ => constantCoeff_powOneSubLog _ _ _]
  refine LMOVSeries.coeff_exp_subst_congr (by simp [constantCoeff_powOneSubLog]) hU0 n
    fun m hm => ?_
  simp only [map_sum, powOneSubLog, PowerSeries.coeff_mk, U]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hswap : ∀ r : ℕ, (∑ i ∈ (N r).support.image Prod.fst, if r ∣ m then
        -((-((r : ℚ) * ∑ ij ∈ (N r).support with ij.1 = i, N r ij) / 2 : ℚ) : RatFunc ℚ) *
          (RatFunc.X ^ i) ^ (m / r) / ((m / r : ℕ) : RatFunc ℚ) else 0) =
      if r ∣ m then ((m / r : ℕ) : RatFunc ℚ)⁻¹ * ((r : RatFunc ℚ) / 2 *
        (N r).sum fun ij c => (c : RatFunc ℚ) * (RatFunc.X ^ ij.1) ^ (m / r)) else 0 := fun r => by
    split_ifs with h
    · rw [Finsupp.sum, ← Finset.sum_fiberwise_of_maps_to
        (t := (N r).support.image Prod.fst) (fun ij h => Finset.mem_image_of_mem Prod.fst h),
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_congr rfl (fun ij hij => by rw [(Finset.mem_filter.1 hij).2] :
        ∀ ij ∈ (N r).support.filter (fun ij => ij.1 = i),
          ((N r ij : ℚ) : RatFunc ℚ) * (RatFunc.X ^ ij.1) ^ (m / r) =
            ((N r ij : ℚ) : RatFunc ℚ) * (RatFunc.X ^ i) ^ (m / r)), ← Finset.sum_mul]
      push_cast
      ring
    · exact Finset.sum_const_zero
  rw [Finset.sum_congr rfl fun r _ => hswap r, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun r => m / r) (fun s => m / s) ?_ ?_ ?_ ?_ ?_
  all_goals intro r hr; simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
  · exact ⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) hr.2) (by omega), Nat.div_le_self _ _⟩,
      Nat.div_dvd_of_dvd hr.2⟩
  · exact ⟨⟨Nat.div_pos hr.1.2 (by omega), (Nat.div_le_self _ _).trans hm⟩,
      Nat.div_dvd_of_dvd hr.2⟩
  · exact Nat.div_div_self hr.2 hm0
  · exact Nat.div_div_self hr.2 hm0
  · rw [Nat.div_div_self hr.2 hm0]

end FurtherTheory.LMOVLimit

end
