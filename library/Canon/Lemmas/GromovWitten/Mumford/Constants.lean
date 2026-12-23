/-
The numbers in Mumford's formula for the Chern characters of the Hodge bundle.
-/
import Canon.Lemmas.CyclicExpansion.CotTerm
import Canon.Lemmas.GopakumarVafa.ConstantMapValue
import Canon.Lemmas.GromovWitten.Mumford.Characters
import Canon.Lemmas.GromovWitten.Numbers.HodgePolynomial

/-!
# The numbers in Mumford's formula

The Chern character of degree `2 (2 p + 1)` of the Hodge bundle is a multiple of Mumford's class.
The factor is `B_(2p+2) / (2p+2)!`.  In genus `l = p + 1` this character is, up to a factor, the
product of `λ_l` and `λ_(l-1)`, as the rank is the genus.  So its integral against `ψ λ_(l-2)` over
`M̄_{l,1}` is known once the factors of the lower characters are, and it is not zero.

## Main definitions

* `GromovWitten.chernPoly j`: the class `λ_j` as a polynomial in the Chern characters.

## Main results

* `GromovWitten.factorial_mul_apply_X_mul`: the character in genus `p + 1`.
* `GromovWitten.IsHodgeFamily.hodgeCharacter_eq`: **Mumford's formula**.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon
open Finset MvPolynomial
open scoped Nat

noncomputable section

namespace GromovWitten

/-- The class `λ_j` as a polynomial in the Chern characters over `ℂ`. -/
def chernPoly (j : ℕ) : MvPolynomial ℕ ℂ :=
  MvPolynomial.map (algebraMap ℚ ℂ) (chernClassPolynomial j)

/-- The exponents of an exponential from its coefficients and those of its inverse. -/
theorem eq_sum_of_isExpSeq {R : Type*} [Ring R] [Algebra ℂ R] {s e f : ℕ → R}
    (he : IsExpSeq s e) (hf : ∀ m, ∑ p ∈ antidiagonal m, e p.1 * f p.2 = if m = 0 then 1 else 0)
    (m : ℕ) : s m = ∑ p ∈ antidiagonal m, (((p.1 + 1 : ℕ) : ℂ) • e (p.1 + 1)) * f p.2 := by
  have h : PowerSeries.mk s * PowerSeries.mk e * PowerSeries.mk f = PowerSeries.mk s := by
    rw [mul_assoc, show PowerSeries.mk e * PowerSeries.mk f = 1 from PowerSeries.ext fun m => by
      simp [PowerSeries.coeff_mul, hf, PowerSeries.coeff_one], mul_one]
  have := congrArg (PowerSeries.coeff m) h
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk] at this
  rw [← this]
  exact sum_congr rfl fun p _ => by rw [he.succ]

/-- **Mumford's relation** for the polynomials over `ℂ`. -/
theorem sum_chernPoly_mul (m : ℕ) :
    ∑ p ∈ antidiagonal m, chernPoly p.1 * ((-1) ^ p.2 * chernPoly p.2) =
      if m = 0 then 1 else 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [chernPoly, chernClassPolynomial]
  have h := congrArg (MvPolynomial.map (algebraMap ℚ ℂ))
    (sum_neg_one_pow_mul_chernClassPolynomial hm)
  rw [if_neg hm, ← map_zero (MvPolynomial.map (algebraMap ℚ ℂ)), ← h, ← Nat.sum_antidiagonal_swap]
  refine (Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => chernPoly j *
    ((-1) ^ i * chernPoly i)) m).trans ?_
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, chernPoly]
  exact sum_congr rfl fun i _ => by ring

/-- In genus `p + 1` the Chern character of degree `2 (2 p + 1)` is, up to a factor, the product of
the classes `λ_(p+1)` and `λ_p`. -/
theorem factorial_mul_apply_X_mul (L : MvPolynomial ℕ ℂ →ₗ[ℂ] ℂ) {r : ℕ} {Q : MvPolynomial ℕ ℂ}
    (hL : ∀ i j, r + 2 < j → L (chernPoly j * chernPoly i * Q) = 0) :
    ((2 * (r + 1) + 1)! : ℂ) * L (X (r + 1) * Q) =
      (-1) ^ (r + 1) * L (chernPoly (r + 2) * chernPoly (r + 1) * Q) := by
  have e := congrArg (fun P => L (P * Q)) (eq_sum_of_isExpSeq (e := chernPoly)
    (f := fun j => (-1) ^ j * chernPoly j) isExpSeq_chernClassPolynomial sum_chernPoly_mul
      (2 * (r + 1)))
  have h1 : ∀ i j : ℕ, L ((((i + 1 : ℕ) : ℂ) • chernPoly (i + 1)) * ((-1) ^ j * chernPoly j) * Q) =
      (i + 1 : ℕ) * (-1) ^ j * L (chernPoly (i + 1) * chernPoly j * Q) := fun i j => by
    refine (congrArg L ?_).trans (map_smul L _ _)
    simp only [smul_eq_C_mul, map_mul, map_pow, map_neg, map_one]
    ring
  simp only [even_two_mul, if_true, Nat.mul_div_cancel_left _ two_pos, sum_mul, map_sum] at e
  rw [mul_assoc, C_mul', map_smul, smul_eq_mul] at e
  rw [e, sum_eq_add (r, r + 2) (r + 1, r + 1) (by simp) (fun x hx hne => ?_)
    (fun h => absurd (HasAntidiagonal.mem_antidiagonal.2 (by omega)) h)
    (fun h => absurd (HasAntidiagonal.mem_antidiagonal.2 (by omega)) h), h1, h1,
    mul_comm (chernPoly (r + 1))]
  · push_cast
    ring
  · rw [HasAntidiagonal.mem_antidiagonal] at hx
    rw [h1]
    rcases lt_or_ge (r + 2) x.2 with h | h
    · rw [mul_comm (chernPoly (x.1 + 1)), hL _ _ h, mul_zero]
    · rw [hL _ _ ?_, mul_zero]
      simp only [ne_eq, Prod.ext_iff, not_and] at hne
      omega

/-- The polynomial for `λ_j` has variables of degree at most `j` only. -/
theorem chernPoly_mem_supported (j : ℕ) : chernPoly j ∈ supported ℂ {q | 2 * q + 1 ≤ j} := by
  rw [mem_supported, chernPoly]
  refine (Finset.coe_subset.2 (vars_map _ _)).trans ((mem_supported (R := ℚ)).1 ?_)
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  obtain _ | j := j
  · rw [chernClassPolynomial]
    exact one_mem _
  rw [chernClassPolynomial]
  refine mul_mem (Subalgebra.algebraMap_mem _ _) (sum_mem fun i _ => mul_mem
    (mul_mem (Subalgebra.algebraMap_mem _ _) (X_mem_supported.2 ?_))
      (supported_mono (fun q hq => ?_) (ih (j - 2 * i) (by omega))))
  · have := i.2
    show 2 * (i : ℕ) + 1 ≤ j + 1
    omega
  · have : 2 * q + 1 ≤ j - 2 * i := hq
    show 2 * q + 1 ≤ j + 1
    omega

/-- Linear forms with proportional values on the monomials in some of the variables. -/
theorem mul_evalMonomials_eq_of_mem_supported {f f' : Multiset ℕ → ℂ} {S : Set ℕ} {a b : ℂ}
    (h : ∀ c : Multiset ℕ, (∀ q ∈ c, q ∈ S) → b * f c = a * f' c) {Q : MvPolynomial ℕ ℂ}
    (hQ : Q ∈ supported ℂ S) : b * evalMonomials f Q = a * evalMonomials f' Q := by
  rw [Q.as_sum, map_sum, map_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [evalMonomials_monomial, evalMonomials_monomial, mul_left_comm, mul_left_comm a,
    h _ fun q hq => mem_supported.1 hQ
      ((mem_vars_iff_mem_support q).2 ⟨s, hs, (Finsupp.mem_toMultiset s q).1 hq⟩)]

/-- The number of the recursion for the integral of `ψ λ_l λ_(l-1) λ_(l-2)` in genus `l` is not
zero. -/
theorem hodgeNumber_prod_ne_zero (r : ℕ) :
    hodgeNumber (r + 2) {1} (X (r + 2) * (X (r + 1) * X r) : MvPolynomial ℕ ℂ) ≠ 0 := by
  have hB : ∀ m, m ≠ 0 → |bernoulli (2 * m)| ≠ 0 := fun m hm h => by
    have := CyclicExpansion.bernoulliFun_zero_ne_zero (k := 2 * m) (by omega) (even_two_mul m)
    rw [bernoulliFun_eval_zero, abs_eq_zero.1 h, Rat.cast_zero] at this
    exact this rfl
  have hV : ∀ (d : Multiset ℕ) (i : ℕ) (P : MvPolynomial ℕ ℚ), r + 2 < i →
      hodgeNumber (r + 2) d (X i * P) = 0 := fun d i P hi =>
    hodgeNumber_X_mul_eq_zero_of_single (fun _ _ d hi => hodgeNumber_X_eq_zero hi d) hi d P
  have h3 := GopakumarVafa.hodgeNumber_cube_one hV (by omega)
    fun _ hd => GopakumarVafa.sum_hodgeNumber_one_part (by omega) hd
  rw [Nat.add_sub_cancel_right (r + 1) 1] at h3
  intro h0
  have h0' : hodgeNumber (r + 2) {1} (X (r + 2) * (X (r + 1) * X r) : MvPolynomial ℕ ℚ) = 0 := by
    refine (algebraMap ℚ ℂ).injective ?_
    rw [map_hodgeNumber, map_zero, ← h0]
    simp
  let q := Ideal.Quotient.mk (GopakumarVafa.integralKernel (r + 2) {1})
  have h2 : q (X (r + 1)) ^ 2 = 2 * q (X (r + 2)) * q (X r) :=
    GopakumarVafa.sq_eq_two_mul_of_relation (c := fun i => q (X i)) (g := r + 2) (by omega)
    (fun k hk => by
      have h := Ideal.Quotient.eq_zero_iff_mem.2
        (GopakumarVafa.sum_neg_one_pow_mul_mem_integralKernel (r + 2) {1} hk)
      simpa [q] using h)
    fun i hi => Ideal.Quotient.eq_zero_iff_mem.2 (GopakumarVafa.X_mem_integralKernel hV _ hi)
  have h4 : hodgeNumber (r + 2) {1} (X (r + 1) ^ 3 : MvPolynomial ℕ ℚ) =
      hodgeNumber (r + 2) {1} (C 2 * (X (r + 2) * (X (r + 1) * X r)) : MvPolynomial ℕ ℚ) := by
    rw [← GopakumarVafa.quotientIntegral_mk, ← GopakumarVafa.quotientIntegral_mk]
    refine congrArg _ ?_
    show q _ = q _
    simp only [map_pow, map_mul, map_ofNat]
    linear_combination q (X (r + 1)) * h2
  rw [hodgeNumber_C_mul, h0', mul_zero, h3, show 2 * (r + 2) - 2 = 2 * (r + 1) by omega] at h4
  refine div_ne_zero (mul_ne_zero (hB _ (by omega)) (hB _ (by omega))) ?_ h4
  positivity

namespace IsHodgeFamily

variable {M : ModuliIntersectionData.{1}} {lam : ∀ g n, ℕ → evenRing (M.space g n)}
  (H : IsHodgeFamily M lam) (hM : M.IsDeligneMumford) (hfree : HasFreeClasses M)
  (hψ : ∀ g n, 1 ≤ n → 2 < 2 * g + n → ∀ k : Fin n → ℕ,
    M.integral g n (psiProduct M k) = psiNumber g (univ.val.map k))
  (h1 : M.integral 1 1 (lam 1 1 1) = 1 / 24)
include H hM hfree hψ h1

/-- **Mumford's formula** for the Chern characters of the Hodge bundle. -/
theorem hodgeCharacter_eq (p : ℕ) : ∀ g n, 1 ≤ n → 2 < 2 * g + n →
    (hodgeCharacter lam p g n : ComplexCohomology (M.space g n)) =
      bernoulliFactor p • mumfordClass M (2 * p + 1) g n := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  obtain ⟨a, ha⟩ := H.exists_hodgeCharacter_eq_smul hM hfree p
  suffices h : a = bernoulliFactor p by rwa [h] at ha
  obtain _ | r := p
  · rw [eq_of_hodgeCharacter_zero (a := a) hM ((congrArg Subtype.val hodgeCharacter_zero).symm.trans
      (ha 1 1 le_rfl (by norm_num))) h1, bernoulliFactor]
    norm_num [bernoulli_two]
  have hs : 2 < 2 * (r + 2) + 1 := by omega
  let k : Fin 1 → ℕ := fun _ => 1
  let f : Multiset ℕ → ℂ := fun c => insertedIntegral M (hodgeCharacter lam) (r + 2) c k
  let f' : Multiset ℕ → ℂ := fun c => chNumber (r + 2) c {1}
  have hf : ∀ c : Multiset ℕ, (∀ q ∈ c, q < r + 1) → ∀ g n, 1 ≤ n → 2 < 2 * g + n →
      ∀ k : Fin n → ℕ, insertedIntegral M (hodgeCharacter lam) g c k =
        chNumber g c (univ.val.map k) := fun c hc =>
    insertedIntegral_eq_of_pos hM H.isHodgeCharacter hψ c fun j hj => ih j (hc j hj)
  have hf1 : ∀ c : Multiset ℕ, (∀ q ∈ c, q < r + 1) →
      bernoulliFactor (r + 1) * f ((r + 1) ::ₘ c) = a * f' ((r + 1) ::ₘ c) := fun c hc => by
    have := integral_mumfordClass_mul_insertedClass (b := bernoulliFactor) (Ψ := chNumber) hM
      H.isHodgeCharacter hs (r + 1) c k (fun g c d hd => by
        rw [chNumber, hodgeCharNumber_eq_zero_of_unstable g c d hd, Rat.cast_zero])
      fun e he => hf e fun q hq => hc q (Multiset.mem_of_le he hq)
    have e : f ((r + 1) ::ₘ c) = a * M.integral (r + 2) 1
        (mumfordClass M (2 * (r + 1) + 1) (r + 2) 1 *
          insertedClass M (hodgeCharacter lam) (r + 2) c k) := by
      rw [← smul_eq_mul, ← map_smul, ← smul_mul_assoc, ← ha _ _ le_rfl hs, ← MulMemClass.coe_mul]
      simp only [f, insertedIntegral, insertedClass, Multiset.map_cons, Multiset.prod_cons,
        mul_left_comm]
    rw [e, mul_left_comm, this, insertNumber_chNumber, ← hodgeCharNumber_cons_eq]
    rfl
  have hL : ∀ i j, r + 2 < j →
      evalMonomials f (chernPoly j * chernPoly i * chernPoly r) = 0 := fun i j hj => by
    rw [← integral_aeval_eq_evalMonomials, map_mul, map_mul, chernPoly,
      ← H.eq_aeval_hodgeCharacter hM hfree hs j, H.eq_zero _ _ hs j hj, zero_mul, zero_mul,
      mul_zero]
    exact map_zero _
  have hL' : ∀ i j, evalMonomials f' (chernPoly j * chernPoly i * chernPoly r) =
      hodgeNumber (r + 2) {1} (X j * (X i * X r) : MvPolynomial ℕ ℂ) := fun i j => by
    rw [hodgeNumber_eq_evalMonomials, ← mul_assoc]
    simp only [eval₂_mul, eval₂_X, eq_ratCast]
    rfl
  have hS : ∀ j ≤ r + 2, chernPoly j ∈ supported ℂ {q | q < r + 1} := fun j hj =>
    supported_mono (fun q (hq : 2 * q + 1 ≤ j) => show q < r + 1 by omega)
      (chernPoly_mem_supported j)
  have e1 := factorial_mul_apply_X_mul (evalMonomials f) hL
  have e2 := factorial_mul_apply_X_mul (evalMonomials f') (Q := chernPoly r) fun i j hj => by
    rw [hL', hodgeNumber_X_mul_eq_zero_of_single
      (fun _ _ d hi => hodgeNumber_X_eq_zero hi d) hj]
  have e3 := mul_evalMonomials_eq_of_mem_supported (f := f) (f' := f') (a := 1) (b := 1)
    (fun c hc => congrArg (1 * ·) (hf c hc (r + 2) 1 le_rfl hs k))
    (mul_mem (mul_mem (hS (r + 2) le_rfl) (hS (r + 1) (by omega))) (hS r (by omega)))
  have e4 := mul_evalMonomials_eq_of_mem_supported hf1 (hS r (by omega))
  rw [one_mul, one_mul] at e3
  have e5 := mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    (e1.trans ((congrArg _ e3).trans e2.symm))
  rw [← evalMonomials_X_mul, ← evalMonomials_X_mul, e5] at e4
  refine (mul_right_cancel₀ (fun h0 => ?_) e4).symm
  rw [h0, mul_zero, hL'] at e2
  exact hodgeNumber_prod_ne_zero r
    ((mul_eq_zero.1 e2.symm).resolve_left (pow_ne_zero _ (by norm_num)))

end IsHodgeFamily

end GromovWitten
