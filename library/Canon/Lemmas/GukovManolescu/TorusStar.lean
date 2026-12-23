/-
The series of the torus knot as the series of the centre of its graph.
-/
import Canon.Lemmas.GukovManolescu.StarSeries
import Canon.Lemmas.GukovManolescu.SurgeryFormula
import Canon.Lemmas.GukovManolescu.TorusExpansion

/-!
# The series of a torus knot from its graph

* `GukovManolescu.exists_torusCoeff_surgery`: the coefficients of the series of `T(a, b)` are,
  after antisymmetrisation, a series of the centre of its two-leg graph.

Lemma-level file: no notion of the library is defined here.
-/

open scoped LaurentPolynomial

namespace GukovManolescu

open Plumbing in
/-- The series of the centre of the graph of `T(a, b)`, normalised to agree with the series of
the torus knot, with the surgery formula of that graph. -/
theorem exists_torusCoeff_surgery {a b l₁ l₂ : ℕ} {k₁ : Fin (l₁ + 1) → ℤ}
    {k₂ : Fin (l₂ + 1) → ℤ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : Int.gcd (a : ℤ) (b : ℤ) = 1)
    (hlegs : IsTorusKnotLegs a b k₁ k₂) (hneg : (twoLegStar k₁ k₂).IsNegativeDefinite)
    (hdet : IsUnit (twoLegStar k₁ k₂).linkingMatrix.det) :
    ∃ (σ d₀ : ℚ) (φ : ℤ → HahnSeries ℚ ℚ), (σ = 1 ∨ σ = -1) ∧
      (∀ k e, (φ k).coeff e = σ * ∑ᶠ l ∈ {l : Fin (1 + (l₁ + 1) + (l₂ + 1)) → ℤ |
        (twoLegStar k₁ k₂).IsKnotLabel
            (Fin.castAdd (l₂ + 1) (Fin.castAdd (l₁ + 1) (0 : Fin 1))) l ∧
          (twoLegStar k₁ k₂).knotPower
            (Fin.castAdd (l₂ + 1) (Fin.castAdd (l₁ + 1) (0 : Fin 1))) l = k ∧
          (twoLegStar k₁ k₂).knotExponent l + d₀ = e},
        (twoLegStar k₁ k₂).knotWeight
          (Fin.castAdd (l₂ + 1) (Fin.castAdd (l₁ + 1) (0 : Fin 1))) l) ∧
      antisymmetrization (torusCoeff b a) = φ := by
  obtain ⟨σ, d₀, φ, hσ, hφ, hval⟩ := exists_torus_plumbingSeries ha hb hab hlegs hneg hdet
  refine ⟨σ, d₀, φ, hσ, hφ, ?_⟩
  have key : ∀ m : ℤ, Odd m → 0 < m → torusCoeff b a m = (2 : ℚ) • φ m := by
    intro m hm hm0
    obtain ⟨h1, h2⟩ := hval m hm hm0
    rw [torusCoeff, show ((m : ℚ) ^ 2 + ((b : ℚ) * a) ^ 2 - (b : ℚ) ^ 2 - (a : ℚ) ^ 2) /
        (4 * b * a) = ((m : ℚ) ^ 2 + (a : ℚ) ^ 2 * (b : ℚ) ^ 2 - (a : ℚ) ^ 2 - (b : ℚ) ^ 2) /
        (4 * (a * b)) by ring, torusSign]
    have hm' : ∀ x y : ℤ, x = y → (2 * (b : ℤ) * a ∣ m - x ↔ 2 * (a : ℤ) * b ∣ m - y) := by
      rintro x _ rfl
      rw [mul_right_comm]
    simp only [hm' _ (a * b + b * 1 + a * -1) (show (b : ℤ) * a + b - a = _ by ring),
      hm' _ (a * b + b * -1 + a * 1) (show (b : ℤ) * a - b + a = _ by ring),
      hm' _ (a * b + b * 1 + a * 1) (show (b : ℤ) * a + b + a = _ by ring),
      hm' _ (a * b + b * -1 + a * -1) (show (b : ℤ) * a - b - a = _ by ring)]
    have hs : ∀ e x : ℚ, (2 : ℚ) • HahnSeries.single e x = HahnSeries.single e (2 * x) := by
      intro e x
      ext i
      rw [HahnSeries.coeff_smul, HahnSeries.coeff_single, HahnSeries.coeff_single, smul_eq_mul,
        mul_ite, mul_zero]
    split_ifs with hp hn
    · rcases hp with h | h
      · rw [h1 1 (-1) (by simp) (by simp) h, hs]
        norm_num
      · rw [h1 (-1) 1 (by simp) (by simp) h, hs]
        norm_num
    · rcases hn with h | h
      · rw [h1 1 1 (by simp) (by simp) h, hs]
        norm_num
      · rw [h1 (-1) (-1) (by simp) (by simp) h, hs]
        norm_num
    · rw [h2 ?_, smul_zero, Int.cast_zero, map_zero]
      push Not at hp hn
      rintro e₁ e₂ (rfl | rfl) (rfl | rfl)
      exacts [hn.1, hp.1, hp.2, hn.2]
  conv_rhs => rw [← Plumbing.Graph.antisymmetrization_two_smul hdet hφ]
  funext k
  simp only [antisymmetrization_eq_ite]
  split_ifs with hk hk0
  · rw [key k hk hk0]
  · rw [key (-k) hk.neg (by rcases hk with ⟨j, rfl⟩; omega)]
  · rfl

end GukovManolescu
