/-
Logarithms of plethystic exponentials in one variable.
-/
import Canon.Lemmas.FoamCategories.KnotsQuivers.AdamsExponentialCoeff
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.MvPolynomial.Supported

/-!
# Logarithms of plethystic exponentials in one variable

* the recursion of the coefficients of `exp S`, and the first two of them;
* rescaling commutes with the exponential;
* if `P = exp (∑ ψ_s (f_d) x ^ (s d) / s)`, then `f_r` is a universal polynomial in the
  `ψ_{d₂} (P_{d₁})` with `d₁ d₂ ≤ r`.
-/

noncomputable section

namespace FurtherTheory.LMOVSeries

open KnotsQuivers PowerSeries

variable {K : Type*} [Field K] [CharZero K]

/-- The recursion of the coefficients of an exponential. -/
theorem coeff_succ_exp_subst {S : PowerSeries K} (hS : constantCoeff S = 0) (n : ℕ) :
    coeff (n + 1) ((exp K).subst S) = ((n : K) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1),
      coeff k ((exp K).subst S) * (coeff (n - k + 1) S * ((↑(n - k) : K) + 1)) := by
  have h := congrArg (coeff n) (derivative_exp_subst hS)
  rw [coeff_derivative, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      fun i j => coeff i ((exp K).subst S) * coeff j (d⁄dX K S)] at h
  simp only [coeff_derivative] at h
  rw [← h, mul_comm, mul_assoc, mul_inv_cancel₀ (Nat.cast_add_one_ne_zero n), mul_one]

/-- The linear coefficient of an exponential. -/
theorem coeff_one_exp_subst {S : PowerSeries K} (hS : constantCoeff S = 0) :
    coeff 1 ((exp K).subst S) = coeff 1 S := by
  have h := coeff_succ_exp_subst hS 0
  simpa [constantCoeff_exp_subst hS] using h

/-- The quadratic coefficient of an exponential. -/
theorem coeff_two_exp_subst {S : PowerSeries K} (hS : constantCoeff S = 0) :
    coeff 2 ((exp K).subst S) = coeff 2 S + coeff 1 S ^ 2 / 2 := by
  have h := coeff_succ_exp_subst hS 1
  simp [Finset.sum_range_succ, constantCoeff_exp_subst hS, coeff_one_exp_subst hS] at h
  rw [h]
  ring

/-- The coefficient at `n` of an exponential depends only on those of the exponent up to `n`. -/
theorem coeff_exp_subst_congr {S T : PowerSeries K} (hS : constantCoeff S = 0)
    (hT : constantCoeff T = 0) (n : ℕ) (h : ∀ m ≤ n, coeff m S = coeff m T) :
    coeff n ((exp K).subst S) = coeff n ((exp K).subst T) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [constantCoeff_exp_subst hS, constantCoeff_exp_subst hT]
    rw [coeff_succ_exp_subst hS, coeff_succ_exp_subst hT]
    refine congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [ih k (by omega) fun m hm => h m (by omega), h _ (by omega)]

/-- Rescaling commutes with the exponential. -/
theorem rescale_exp_subst (u : K) {S : PowerSeries K} (hS : constantCoeff S = 0) :
    rescale u ((exp K).subst S) = (exp K).subst (rescale u S) := by
  have h0 : constantCoeff (rescale u S) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply, hS,
      mul_zero]
  ext m
  rw [coeff_rescale, coeff_subst' (HasSubst.of_constantCoeff_zero' hS),
    coeff_subst' (HasSubst.of_constantCoeff_zero' h0), mul_finsum]
  · refine finsum_congr fun d => ?_
    rw [← map_pow, coeff_rescale, smul_eq_mul, smul_eq_mul]
    ring

/-- The ratio of an exponential at `u x` and at `x` is the exponential of the difference. -/
theorem rescale_mul_inv (u : K) {S : PowerSeries K} (hS : constantCoeff S = 0) :
    rescale u ((exp K).subst S) * ((exp K).subst S)⁻¹ = (exp K).subst (rescale u S - S) := by
  have h0 : constantCoeff (rescale u S - S) = 0 := by
    rw [map_sub, hS, sub_zero, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale,
      coeff_zero_eq_constantCoeff_apply, hS, mul_zero]
  have e : rescale u ((exp K).subst S) = (exp K).subst (rescale u S - S) * (exp K).subst S := by
    rw [← exp_subst_add h0 hS, sub_add_cancel, rescale_exp_subst u hS]
  rw [e, mul_assoc, PowerSeries.mul_inv_cancel _
    (by rw [constantCoeff_exp_subst hS]; exact one_ne_zero), mul_one]

omit [CharZero K] in
/-- The first coefficients of a series `P` with `P (1 - c x) = 1`. -/
theorem coeff_of_mul_one_sub {P : PowerSeries K} {c : K} (h : P * (1 - monomial 1 c) = 1) :
    coeff 1 P = c ∧ coeff 2 P = c ^ 2 := by
  have e : (monomial 1 c : PowerSeries K) = C c * X :=
    monomial_eq_C_mul_X_pow c 1 |>.trans (by rw [pow_one])
  have h0 := congrArg (coeff 0) h
  have h1 := congrArg (coeff 1) h
  have h2 := congrArg (coeff 2) h
  rw [mul_sub, mul_one, e, ← mul_assoc, map_sub] at h0 h1 h2
  simp only [coeff_zero_mul_X, coeff_succ_mul_X, coeff_mul_C, coeff_one] at h0 h1 h2
  simp at h0 h1 h2
  rw [h0] at h1
  refine ⟨by linear_combination h1, ?_⟩
  linear_combination h2 + c * h1

/-- The index pairs of the coefficients that enter the `r`-th function. -/
def indices (r : ℕ) : Set (ℕ × ℕ) := {d | 1 ≤ d.1 ∧ 1 ≤ d.2 ∧ d.1 * d.2 ≤ r}

/-- If `P = exp (∑ ψ_s (f_d) x ^ (s d) / s)` for operations with `ψ_1 = id` and
`ψ_s ψ_t = ψ_{st}`, then `f_r` is a polynomial with rational coefficients, the same for all `f`,
in the `ψ_{d₂} (P_{d₁})` with `d₁ d₂ ≤ r`. -/
theorem exists_universal_polynomial (ψ : ℕ → K →+* K) (hone : ψ 1 = RingHom.id K)
    (hmul : ∀ s t, s ≠ 0 → t ≠ 0 → ∀ x, ψ s (ψ t x) = ψ (s * t) x) {r : ℕ} (hr : r ≠ 0) :
    ∃ Q ∈ MvPolynomial.supported ℚ (indices r), ∀ P f : PowerSeries K,
      P = (exp K).subst (adamsSum ψ f : PowerSeries K) →
      coeff r f = MvPolynomial.aeval (fun d : ℕ × ℕ => ψ d.2 (coeff d.1 P)) Q := by
  let S : PowerSeries K → PowerSeries K := fun f => adamsSum ψ f
  have hS0 : ∀ f, constantCoeff (S f) = 0 := fun f => constantCoeff_adamsSum ψ f
  let G : ℕ × ℕ → (PowerSeries K → K) := fun d f => ψ d.2 (coeff d.1 ((exp K).subst (S f)))
  let A : ℕ → Subalgebra ℚ (PowerSeries K → K) := fun k => Algebra.adjoin ℚ (G '' indices k)
  have hA : ∀ {k l}, k ≤ l → A k ≤ A l := fun h => Algebra.adjoin_mono
    (Set.image_mono fun d hd => ⟨hd.1, hd.2.1, hd.2.2.trans h⟩)
  have hscal : ∀ (k : ℕ) (c : ℚ), (fun _ => (c : K) : PowerSeries K → K) ∈ A k := fun k c => by
    have := (A k).algebraMap_mem c
    convert this using 1
    funext f
    simp [Pi.algebraMap_apply]
  have hE : ∀ {j k}, 1 ≤ j → j ≤ k → (fun f => coeff j ((exp K).subst (S f))) ∈ A k :=
    fun {j k} h1 h2 => Algebra.subset_adjoin
      ⟨(j, 1), ⟨h1, le_rfl, by simpa using h2⟩, by funext f; simp [G, hone]⟩
  -- the coefficients of the logarithm
  have hlog : ∀ n, (fun f => coeff n (S f)) ∈ A n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · simpa [hS0, coeff_zero_eq_constantCoeff_apply] using hscal 0 0
      have e : (fun f => coeff (n + 1) (S f)) =
          (fun f => coeff (n + 1) ((exp K).subst (S f))) -
            (fun _ => (((n : ℚ) + 1)⁻¹ : ℚ) : PowerSeries K → K) *
              ∑ k ∈ Finset.range n, (fun f => coeff (k + 1) ((exp K).subst (S f))) *
                ((fun f => coeff (n - (k + 1) + 1) (S f)) *
                  (fun _ => (((↑(n - (k + 1)) : ℚ) + 1 : ℚ) : K))) := by
        funext f
        simp only [Pi.sub_apply, Pi.mul_apply, Finset.sum_apply]
        have h := coeff_succ_exp_subst (hS0 f) n
        rw [Finset.sum_range_succ', coeff_zero_eq_constantCoeff_apply,
          constantCoeff_exp_subst (hS0 f), Nat.sub_zero, one_mul, mul_add,
          mul_comm (coeff (n + 1) (S f)), ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_add_one_ne_zero n), one_mul] at h
        rw [h]
        push_cast
        ring
      rw [e]
      refine sub_mem (hE (by omega) le_rfl) (mul_mem (hscal _ _) (sum_mem fun k hk => ?_))
      have hk' := Finset.mem_range.1 hk
      exact mul_mem (hE (by omega) (by omega))
        (mul_mem (hA (by omega) (ih _ (by omega))) (hscal _ _))
  -- an operation sends the pairs below `k` to pairs below `s k`
  have hψ : ∀ {s k : ℕ}, s ≠ 0 → ∀ F ∈ A k, (fun f => ψ s (F f)) ∈ A (s * k) := by
    intro s k hs F hF
    induction hF using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨d, hd, rfl⟩ := hx
      exact Algebra.subset_adjoin ⟨(d.1, s * d.2),
        ⟨hd.1, one_le_mul (Nat.one_le_iff_ne_zero.2 hs) hd.2.1,
          by rw [mul_left_comm]; exact Nat.mul_le_mul le_rfl hd.2.2⟩,
        by funext f; exact (hmul s d.2 hs (Nat.one_le_iff_ne_zero.1 hd.2.1) _).symm⟩
    | algebraMap c =>
      convert hscal (s * k) c using 1
      funext f
      simp [Pi.algebraMap_apply]
    | add x y _ _ hx hy =>
      convert add_mem hx hy using 1
      funext f
      simp
    | mul x y _ _ hx hy =>
      convert mul_mem hx hy using 1
      funext f
      simp
  -- the functions
  have hf : ∀ n, n ≠ 0 → (fun f => coeff n f) ∈ A n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have e : (fun f => coeff n f) = (fun f => coeff n (S f)) -
          ∑ s ∈ ((Finset.Icc 1 n).filter (· ∣ n)).erase 1,
            (fun _ => (((s : ℚ)⁻¹ : ℚ) : K)) * fun f => ψ s (coeff (n / s) f) := by
        funext f
        simp only [Pi.sub_apply, Pi.mul_apply, Finset.sum_apply, S]
        rw [coeff_adamsSum, ← Finset.add_sum_erase _ _ (show 1 ∈ (Finset.Icc 1 n).filter (· ∣ n) by
          simp [Nat.one_le_iff_ne_zero, hn])]
        simp [hone]
      rw [e]
      refine sub_mem (hlog n) (sum_mem fun s hs => mul_mem (hscal _ _) ?_)
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hs
      obtain ⟨t, rfl⟩ := hs.2.2
      rw [Nat.mul_div_cancel_left t (by omega)]
      have ht : t ≠ 0 := fun h => hn (by simp [h])
      exact hψ (by omega) _ (ih t (lt_mul_left (Nat.pos_of_ne_zero ht) (by omega)) ht)
  have hmem := hf r hr
  rw [show A r = (MvPolynomial.supported ℚ (indices r)).map (MvPolynomial.aeval G) by
    rw [MvPolynomial.supported_eq_adjoin_X, AlgHom.map_adjoin, ← Set.image_comp]
    simp [A]] at hmem
  obtain ⟨Q, hQ, hQ'⟩ := hmem
  refine ⟨Q, hQ, fun P f hP => ?_⟩
  subst hP
  have h1 := congrFun hQ' f
  rw [← h1]
  exact MvPolynomial.comp_aeval_apply G (Pi.evalAlgHom ℚ (fun _ : PowerSeries K => K) f) Q

end FurtherTheory.LMOVSeries

end
