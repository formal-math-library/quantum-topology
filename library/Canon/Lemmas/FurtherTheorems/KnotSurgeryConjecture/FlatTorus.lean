import Canon.Lemmas.FurtherTheorems.KnotSurgeryConjecture.FlatSeries
import Canon.Lemmas.FurtherTheorems.KnotSurgeryConjecture.HomogeneousKnot

/-!
# Changes of the series of the trefoil by a flat series

The printed series of the trefoil keeps its expansion at `q = 1` when a flat series is added to its
coefficients, or when it is multiplied by `1 + η / 3` for the flat series `η`.

## Main results

* `FurtherTheorems.KnotSurgeryConjecture.trefoil_mul_flat`
* `FurtherTheorems.KnotSurgeryConjecture.trefoil_add_flat`
-/

open GukovManolescu LaurentPolynomial
open scoped LaurentPolynomial Manifold

namespace FurtherTheorems.KnotSurgeryConjecture

/-- The sum of two integral series is integral. -/
theorem isTwoPowerIntegral_add {c : ℕ} {δ : ℚ} {f g : HahnSeries ℚ ℚ}
    (hf : IsTwoPowerIntegral c δ f) (hg : IsTwoPowerIntegral c δ g) :
    IsTwoPowerIntegral c δ (f + g) := by
  obtain ⟨φ, hφ, hf⟩ := hf
  obtain ⟨γ, hγ, hg⟩ := hg
  refine ⟨φ + γ, fun a => ?_, fun e he => ?_⟩
  · rw [HahnSeries.coeff_add, HahnSeries.coeff_add, hφ, hγ]
    push_cast
    ring
  · by_cases h : f.coeff e = 0
    · exact hg e fun h' => he (by rw [HahnSeries.coeff_add, h, h', add_zero])
    · exact hf e h

theorem smul_single (r e c : ℚ) :
    r • (HahnSeries.single e c : HahnSeries ℚ ℚ) = HahnSeries.single e (r * c) := by
  ext i
  rw [HahnSeries.coeff_smul, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

/-- The coefficients of the printed series of a torus knot are monomials. -/
theorem exists_antisymmetrization_torusCoeff_eq (a b : ℕ) (k : ℤ) :
    ∃ e c, antisymmetrization (torusCoeff a b) k = HahnSeries.single e c := by
  rw [antisymmetrization_eq_ite]
  split_ifs
  · exact ⟨_, _, smul_single ..⟩
  · exact ⟨_, _, by rw [torusCoeff, smul_single, ← HahnSeries.single_neg]⟩
  · exact ⟨0, 0, by simp⟩

/-- The factor `1 + η / 3` keeps the expansion of a monomial. -/
theorem hasExpExpansion_mul_flat {e c : ℚ} {A : ℕ → ℝ}
    (h : HasExpExpansion (HahnSeries.single e c) A) :
    HasExpExpansion ((1 + (1 / 3 : ℚ) • flatSeries) * HahnSeries.single e c) A := by
  have h1 := h.add (hasExpExpansion_single_mul_flatSeries e (1 / 3 * c))
  rw [add_zero] at h1
  convert h1 using 1
  rw [add_mul, one_mul, ← smul_single, smul_mul_assoc, smul_mul_assoc, mul_comm flatSeries]

/-- **The series of the trefoil times `1 + η / 3`** is killed and has the right expansion, but is
not integral. -/
theorem trefoil_mul_flat :
    (∀ (t : ℚ[T;T⁻¹]ˣ) (J : ℤ → ℚ[T;T⁻¹]) (α : Polynomial (Polynomial ℚ[T;T⁻¹])),
      (t : ℚ[T;T⁻¹]) = T 1 →
      ColoredJones.IsJonesFunction (Knot.torusKnot 2 3 (by decide))
        (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
      QHolonomic.IsRecurrencePolynomial t J α → ∀ k, operatorAction α (fun k =>
        (1 + (1 / 3 : ℚ) • flatSeries) * antisymmetrization (torusCoeff 3 2) k) k = 0) ∧
    (∀ (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]),
      MelvinMorton.IsRozanskyExpansion (Knot.torusKnot 2 3 (by decide)) Δ P →
        ∀ k, HasExpExpansion ((1 + (1 / 3 : ℚ) • flatSeries) *
          antisymmetrization (torusCoeff 3 2) k) fun j => boundaryCoeff Δ P j k) ∧
    ∀ c δ, ¬ IsTwoPowerIntegral c δ ((1 + (1 / 3 : ℚ) • flatSeries) *
      antisymmetrization (torusCoeff 3 2) 1) := by
  obtain ⟨-, hkill, hexp⟩ := torusCoeff_series (a := 2) (b := 3) le_rfl (by norm_num) (by decide)
  refine ⟨fun t J α ht hJ hα k => ?_, fun Δ P hP k => ?_, fun c δ ⟨g, hg, hδ⟩ => ?_⟩
  · rw [operatorAction_mul_left, hkill t J α ht hJ hα, mul_zero]
  · have h := hexp Δ P hP k
    obtain ⟨e, c, hec⟩ := exists_antisymmetrization_torusCoeff_eq 3 2 k
    rw [hec] at h ⊢
    exact hasExpExpansion_mul_flat h
  · have h1 : ((1 + (1 / 3 : ℚ) • flatSeries) * antisymmetrization (torusCoeff 3 2) 1).coeff 1 =
        -2 / 3 := by
      rw [trefoil_coeff_one, HahnSeries.coeff_mul_single, sub_self, HahnSeries.coeff_add,
        HahnSeries.coeff_smul, coeff_flatSeries_zero, HahnSeries.coeff_one, if_pos rfl]
      norm_num
    obtain ⟨a, ha⟩ := hδ 1 (by rw [h1]; norm_num)
    have h2 := hg a
    rw [← ha, h1, eq_div_iff (by positivity)] at h2
    have h3 : (3 : ℤ) * -g.coeff a = 2 ^ (c + 1) := by
      have : (3 : ℚ) * -g.coeff a = 2 ^ (c + 1) := by
        rw [← h2, pow_succ]
        ring
      exact_mod_cast this
    have h4 := Int.prime_three.dvd_of_dvd_pow (Dvd.intro _ h3)
    norm_num at h4

/-- The antisymmetrization with a series `η` added at one odd positive index. -/
theorem antisymmetrization_add_single (f : ℤ → HahnSeries ℚ ℚ) (η : HahnSeries ℚ ℚ) {n : ℕ}
    (hn : Odd n) (k : ℤ) : antisymmetrization (fun m => f m + if m = n then η else 0) k =
      antisymmetrization f k + HahnSeries.single 0
        (if k = n then 1 / 2 else if k = -n then -1 / 2 else 0) * η := by
  have hn0 := hn.pos
  have hn' : Odd (n : ℤ) := by exact_mod_cast hn
  have hC : ∀ r : ℚ, HahnSeries.single 0 r * η = r • η := fun r => by
    rw [← HahnSeries.C_apply, HahnSeries.C_mul_eq_smul]
  rw [antisymmetrization_eq_ite, antisymmetrization_eq_ite, hC]
  by_cases hk : Odd k
  · rw [if_pos hk, if_pos hk]
    by_cases hk0 : 0 < k
    · rw [if_pos hk0, if_pos hk0, smul_add, if_neg (show k ≠ -n by omega)]
      split_ifs <;> simp
    · rw [if_neg hk0, if_neg hk0, smul_add, neg_add, if_neg (show k ≠ n by omega)]
      by_cases h : k = -n
      · rw [if_pos (by omega), if_pos h, neg_div, neg_smul]
      · rw [if_neg (by omega), if_neg h, smul_zero, neg_zero, zero_smul]
  · rw [if_neg hk, if_neg hk, if_neg (by rintro rfl; exact hk hn'),
      if_neg (by rintro rfl; exact hk hn'.neg), zero_smul, add_zero]

/-- **The series of the trefoil plus a flat series** at `x^{n/2}` is integral, has the right
expansion, and differs from the printed one at `x^{n/2}` only. -/
theorem trefoil_add_flat {n : ℕ} (hn : Odd n) : ∃ f : ℤ → HahnSeries ℚ ℚ,
    (∀ m, Odd m → 0 < m → IsTwoPowerIntegral 0 0 (f m)) ∧
    (∀ (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]),
      MelvinMorton.IsRozanskyExpansion (Knot.torusKnot 2 3 (by decide)) Δ P →
        ∀ k, HasExpExpansion (antisymmetrization f k) fun j => boundaryCoeff Δ P j k) ∧
    (∀ m : ℕ, m ≠ n → antisymmetrization f m = antisymmetrization (torusCoeff 3 2) m) ∧
      antisymmetrization f n ≠ antisymmetrization (torusCoeff 3 2) n := by
  obtain ⟨hint, -, hexp⟩ := torusCoeff_series (a := 2) (b := 3) le_rfl (by norm_num) (by decide)
  have key := antisymmetrization_add_single (torusCoeff 3 2) flatSeries hn
  refine ⟨fun m => torusCoeff 3 2 m + if m = n then flatSeries else 0, fun m hm hm0 => ?_,
    fun Δ P hP k => ?_, fun m hm => ?_, fun h => ?_⟩
  · by_cases h : m = n
    · simpa only [if_pos h] using
          isTwoPowerIntegral_add (hint m hm hm0) isTwoPowerIntegral_flatSeries
    · simpa only [if_neg h, add_zero] using hint m hm hm0
  · have h := (hexp Δ P hP k).add (hasExpExpansion_single_mul_flatSeries 0
      (if k = n then 1 / 2 else if k = -n then -1 / 2 else 0))
    rwa [add_zero, ← key] at h
  · rw [key, if_neg (by exact_mod_cast hm), if_neg (by have := hn.pos; omega),
      HahnSeries.single_eq_zero, zero_mul, add_zero]
  · rw [key, if_pos rfl, add_eq_left] at h
    have h1 := congrArg (HahnSeries.coeff · 0) h
    simp only [HahnSeries.coeff_single_zero_mul, coeff_flatSeries_zero, HahnSeries.coeff_zero] at h1
    norm_num at h1

end FurtherTheorems.KnotSurgeryConjecture
