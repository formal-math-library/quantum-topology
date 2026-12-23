/-
The rational series of the weights at the box points.
-/
import Canon.Lemmas.Algebra.PolynomialDiffOperator
import Canon.Lemmas.LieSuper.SlTrace.Weyl
import Canon.Lemmas.WRT.OhtsukiCongruence.PSUNormalisation

/-!
# Rational series from values at Weyl representatives

A series in the orthogonal coordinates whose coefficients are the Weyl denominator times products
over the colours of polynomials that permutations multiply by their sign takes at every shifted
integer point `a + s` the value at a Weyl representative, and zero on the walls. When those values
are rational series, the translate by `s` is a series with rational coefficients.

## Main results

* `SlTrace.exists_ratSeries_of_weylValues`
-/

noncomputable section

open Finset MvPolynomial

namespace SlTrace

variable {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

omit [Fintype S] [DecidableEq S] in
/-- A translation does not raise the degrees. -/
theorem exists_degree_le_of_coeff_translate {σ : Type*} [Fintype σ] (a : σ → ℂ)
    (p : MvPolynomial σ ℂ) {e : σ →₀ ℕ} (he : (taylorShift a p).coeff e ≠ 0) :
    ∃ e', p.coeff e' ≠ 0 ∧ e.degree ≤ e'.degree := by
  classical
  rw [p.as_sum, map_sum, MvPolynomial.coeff_sum] at he
  obtain ⟨u, hu, hne⟩ := exists_ne_zero_of_sum_ne_zero he
  refine ⟨u, mem_support_iff.1 hu, ?_⟩
  have hle := le_totalDegree (mem_support_iff.2 hne)
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, ← Finsupp.degree_eq_sum] at hle
  refine hle.trans ?_
  rw [taylorShift, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add, Finsupp.degree_eq_sum]
  refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_)
  have h1 : (X i + C (a i) : MvPolynomial σ ℂ).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (totalDegree_X i).le (by rw [totalDegree_C]; omega))
  calc u i * _ ≤ u i * 1 := Nat.mul_le_mul_left _ h1
    _ = u i := mul_one _

/-- The value of a translate. -/
theorem eval_translate_point {σ : Type*} (s : σ → ℂ) (t : σ → ℂ) (p : MvPolynomial σ ℂ) :
    eval t (taylorShift s p) = eval (t + s) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [taylorShift]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp [taylorShift] at hp ⊢; exact Or.inl hp

/-- **The rational series of the box values.** The translate by `s` of a series of Weyl
denominators times sign-changing colour products, whose values at the Weyl representatives of the
shifted integer points are rational series and which is counted zero on the walls, is a series with
rational coefficients and these values, with finite moments where the series has. -/
theorem exists_ratSeries_of_weylValues {κ : Type*}
    (H : PowerSeries (MvPolynomial (S × Fin (n - 1)) ℂ))
    {Φ : MvPolynomial κ ℂ →ₗ[ℂ] MvPolynomial (S × Fin (n - 1)) ℂ}
    {P : (κ →₀ ℕ) → S → MvPolynomial (Fin n) ℂ}
    (hΦ : ∀ e, Φ (monomial e 1) = ∏ x, cartanPullback x (P e x))
    (hP : ∀ e x, ∀ τ : Equiv.Perm (Fin n),
      rename τ (P e x) = C ((Equiv.Perm.sign τ : ℤ) : ℂ) * P e x)
    (hH : ∀ d, ∃ f, PowerSeries.coeff d H = weylDenominator ℂ S n * Φ f)
    (s : S × Fin (n - 1) → ℂ) (Y : (S × Fin (n - 1) → ℤ) → PowerSeries ℚ)
    (hY : ∀ a : S × Fin (n - 1) → ℤ,
      (∃ (x : S) (i k : Fin n), i ≠ k ∧ Y a = 0 ∧
        ∑ j, ((a (x, j) : ℂ) + s (x, j)) * cartanVector ℂ i j =
          ∑ j, ((a (x, j) : ℂ) + s (x, j)) * cartanVector ℂ k j) ∨
      ∃ (t' : S × Fin (n - 1) → ℂ) (τ : S → Equiv.Perm (Fin n)),
        (∀ x i, ∑ j, ((a (x, j) : ℂ) + s (x, j)) * cartanVector ℂ i j =
          ∑ j, t' (x, j) * cartanVector ℂ (τ x i) j) ∧
        PowerSeries.map (eval t') H = PowerSeries.map (algebraMap ℚ ℂ) (Y a)) :
    ∃ R : PowerSeries (MvPolynomial (S × Fin (n - 1)) ℚ),
      PowerSeries.map (MvPolynomial.map (algebraMap ℚ ℂ)) R =
          PowerSeries.map (taylorShift s).toRingHom H ∧
        (∀ a : S × Fin (n - 1) → ℤ, PowerSeries.map (eval fun p => (a p : ℚ)) R = Y a) ∧
        (FormalGauss.IsSummable H → FormalGauss.IsSummable R) := by
  classical
  have hval : ∀ (a : S × Fin (n - 1) → ℤ) d,
      eval (fun p => (a p : ℂ)) (taylorShift s (PowerSeries.coeff d H)) =
        ((PowerSeries.coeff d (Y a) : ℚ) : ℂ) := fun a d => by
    obtain ⟨f, hf⟩ := hH d
    rw [eval_translate_point, hf]
    rcases hY a with ⟨x, i, k, hik, h0, hw⟩ | ⟨t', τ, hτ, hv⟩
    · rw [eval_weylDenominator_mul_prod_eq_zero hik hw, h0, map_zero, Rat.cast_zero]
    · rw [eval_weylDenominator_mul_eq hΦ hP τ hτ, ← hf, ← PowerSeries.coeff_map, hv,
        PowerSeries.coeff_map, eq_ratCast]
  choose R₀ hR₀ using fun d => FormalGauss.exists_map_eq_of_forall_eval_rat
    (taylorShift s (PowerSeries.coeff d H)) fun a => ⟨_, hval a d⟩
  refine ⟨PowerSeries.mk R₀, PowerSeries.ext fun d => ?_, fun a => PowerSeries.ext fun d => ?_,
    fun hs => ?_⟩
  · rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_mk, hR₀]
    rfl
  · rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    apply (algebraMap ℚ ℂ).injective
    rw [eq_ratCast (algebraMap ℚ ℂ) (PowerSeries.coeff d (Y a)), ← hval a d, ← hR₀ d,
      MvPolynomial.eval_map, ← coe_eval₂Hom, ← RingHom.comp_apply]
    exact RingHom.congr_fun (ringHom_ext (fun r => by simp) fun p => by simp) (R₀ d)
  · have key : ∀ d e, (PowerSeries.coeff d (PowerSeries.mk R₀)).coeff e ≠ 0 →
        ∃ e', (PowerSeries.coeff d H).coeff e' ≠ 0 ∧ e.degree ≤ e'.degree := fun d e he => by
      rw [PowerSeries.coeff_mk] at he
      refine exists_degree_le_of_coeff_translate s _ ?_
      rw [← hR₀, MvPolynomial.coeff_map]
      exact (map_ne_zero _).2 he
    choose D hD using hs.2
    refine ⟨fun d e he => ?_, fun N => ⟨∑ M ∈ range (N + 1), D M, fun e he => ?_⟩⟩
    · obtain ⟨e', he', hle⟩ := key d e he
      exact hle.trans (hs.1 d e' he')
    · obtain ⟨e', he', hle⟩ := key _ e he
      have h2 := hs.1 _ e' he'
      refine hle.trans ((hD (N + e.degree / 2 - e'.degree / 2) e' ?_).trans
        (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))))
      rwa [Nat.sub_add_cancel (by omega)]

end SlTrace

end
