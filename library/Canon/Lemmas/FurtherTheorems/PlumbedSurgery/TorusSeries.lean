/-
The two-variable series of torus knots from their plumbing trees.
-/
import Canon.Lemmas.GukovManolescu.StarSeries
import Canon.Lemmas.FurtherTheorems.PlumbedSurgery.KnotLabels

/-!
# The series of torus knots

On the plumbing tree of the torus knot `T(a, b)` every coefficient of the two-variable series is one
monomial, up to a sign and a power of `q` the one in the formula of Gukov and Manolescu for torus
knots.

## Main results

* `FurtherTheorems.PlumbedSurgery.exists_knotSeries_eq`: the series of a torus knot.
-/

open Plumbing

namespace FurtherTheorems.PlumbedSurgery

/-- **The series of a torus knot.**  Up to a sign and a power of `q`, its coefficient at `x^{m/2}`,
`m > 0`, is `∓ ½ q^{(m² + a² b² - a² - b²) / (4 a b)}` at `m ≡ a b ± b ± a` modulo `2 a b`, with the
product of the two signs, and `0` at the other `m`. -/
theorem exists_knotSeries_eq {a b l₁ l₂ : ℕ} {k₁ : Fin (l₁ + 1) → ℤ} {k₂ : Fin (l₂ + 1) → ℤ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (h : IsTorusKnotLegs a b k₁ k₂)
    (hdet : IsUnit (twoLegStar k₁ k₂).linkingMatrix.det) :
    ∃ τ d : ℚ, (τ = 1 ∨ τ = -1) ∧ ∀ m : ℤ, Odd m → 0 < m →
      (∀ e₁ e₂ : ℤ, (e₁ = 1 ∨ e₁ = -1) → (e₂ = 1 ∨ e₂ = -1) →
        2 * (a : ℤ) * b ∣ m - (a * b + b * e₁ + a * e₂) →
          knotSeries (twoLegGraph h) (Fin.last _) m =
            HahnSeries.single (d + ((m : ℚ) ^ 2 + (a : ℚ) ^ 2 * (b : ℚ) ^ 2 - (a : ℚ) ^ 2 -
              (b : ℚ) ^ 2) / (4 * (a * b))) (τ * (-((e₁ : ℚ) * e₂) / 2))) ∧
      ((∀ e₁ e₂ : ℤ, (e₁ = 1 ∨ e₁ = -1) → (e₂ = 1 ∨ e₂ = -1) →
        ¬ 2 * (a : ℤ) * b ∣ m - (a * b + b * e₁ + a * e₂)) →
          knotSeries (twoLegGraph h) (Fin.last _) m = 0) := by
  obtain ⟨hk₁, hk₂, α, β, he, hc₁, hc₂⟩ := id h
  have he' : (α : ℤ) * b + β * a + 1 = a * b := by exact_mod_cast he
  have hab : Int.gcd (a : ℤ) (b : ℤ) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.1 ⟨b - β, -α, by linear_combination -he'⟩
  obtain ⟨σ, d₀, φ, hσ, hφ, hm⟩ := exists_torus_plumbingSeries ha hb hab h
    (isNegativeDefinite_twoLegStar k₁ k₂ (by omega) (by omega) he hk₁ hk₂ hc₁ hc₂) hdet
  rw [twoLegGraph_eq]
  set Γ := twoLegStar k₁ k₂
  set v : Fin (1 + (l₁ + 1) + (l₂ + 1)) := Fin.castAdd (l₂ + 1) (Fin.castAdd (l₁ + 1) (0 : Fin 1))
  set G := Γ.attachChain v ![-((a : ℤ) * b)]
  set d₁ : ℚ := (3 * ((G.linkingMatrix.map (Int.cast : ℤ → ℝ)).signature : ℚ) -
    ∑ i, (G.weight i : ℚ)) / 4
  set ε : ℚ := -(-1) ^ (G.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia
  have hσ' : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have key (k : ℤ) : knotSeries G (Fin.last _) k = HahnSeries.single (d₁ - d₀) (ε * σ) * φ k := by
    have hs := exists_selfConjugate (m := -((a : ℤ) * b)) (v := v) hdet
    have hc : complementCoeff G (Fin.last _) hs.choose 0 k =
        (HahnSeries.single (d₁ - d₀) (ε * σ) * φ k).coeff := by
      funext e
      rw [complementCoeff_eq hdet hs.choose_spec.1 hs.choose_spec.2, HahnSeries.coeff_single_mul,
        hφ, mul_assoc, ← mul_assoc σ, hσ', one_mul]
      simp only [eq_sub_iff_add_eq, add_assoc, add_sub_cancel]
      rfl
    rw [knotSeries, dif_pos hs, complementSeries, dif_pos (hc ▸ HahnSeries.isPWO_support _)]
    exact HahnSeries.ext hc
  refine ⟨ε * σ, d₁ - d₀, ?_, fun m ho h0 => ⟨fun e₁ e₂ h₁ h₂ hd => ?_, fun hd => ?_⟩⟩
  · obtain h | h := neg_one_pow_eq_or ℚ (G.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia <;>
      rcases hσ with rfl | rfl <;> simp [ε, h]
  · rw [key, (hm m ho h0).1 e₁ e₂ h₁ h₂ hd, HahnSeries.single_mul_single]
  · rw [key, (hm m ho h0).2 hd, mul_zero]

end FurtherTheorems.PlumbedSurgery
