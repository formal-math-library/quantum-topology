/-
The averages of the powers of the peaked function over the group and over the torus.
-/
import Canon.Lemmas.FurtherProofs.VerlindeVolume.TorusSide

/-!
# The averages of the powers of the peaked function

## Main results

* `FurtherProofs.VerlindeVolume.integral_peak_pow_eq`: Weyl's integration formula for them.
-/

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup MeasureTheory Finset
open KTheory KTheory.ConjugationTwisting LowDimensionalTopology.Witten
open scoped Matrix Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherProofs.VerlindeVolume

variable {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)}
  {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {K : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace K] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {e : (Σ j, I j) ≃ ↥b.support}
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- **Weyl's integration formula for the powers of the peaked function.** -/
theorem integral_peak_pow_eq (hG : IsSimplyConnectedCompactForm (matrixSubmonoid K) φ)
    (h : IsAdaptedDecomposition K φ H b C e) {a : ((Σ j, I j) → ℝ) → K}
    (ha : ∀ y, toMatrix K (a y) = NormedSpace.exp (∑ p, y p •
      ((2 * π * Complex.I : ℂ) • φ ((rootSystem H).coroot (e p : H.root) : H)))) (s : ℕ) :
    ∫ g, peak (toMatrix K g) ^ s ∂μ = (∏ j, (Nat.card (C j).weylGroup : ℝ))⁻¹ *
      ∫ y in Set.univ.pi fun _ : Σ j, I j => Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        peak (toMatrix K (a y)) ^ s * torusWeylDensity h.isFiniteType y := by
  let θ : K →* Matrix n n ℂ := (Matrix.unitaryGroup n ℂ).subtype.comp K.subtype
  have hθ : Continuous θ := continuous_subtype_val.comp continuous_subtype_val
  obtain ⟨d, τ, hτ, htr⟩ := exists_trace_eq_normSq_pow hθ s
  have h1 := integral_trace_eq_integral_torus μ hG h ha hτ
  have hpk : ∀ g : K, (τ g).trace =
      ((((Fintype.card n : ℝ) + 1) ^ (2 * s) * peak (toMatrix K g) ^ s : ℝ) : ℂ) := fun g => by
    rw [htr]
    have hn : ((Fintype.card n : ℝ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
    rw [peak, div_pow, pow_mul, mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hn))]
    push_cast
    rfl
  have hn : ((Fintype.card n : ℝ) + 1) ^ (2 * s) ≠ 0 := pow_ne_zero _ (Nat.cast_add_one_ne_zero _)
  simp only [hpk, ← Complex.ofReal_mul] at h1
  rw [integral_complex_ofReal, integral_complex_ofReal] at h1
  simp only [mul_assoc, integral_const_mul] at h1
  have h2 : (∏ j, (Nat.card (C j).weylGroup : ℂ))⁻¹ =
      (((∏ j, (Nat.card (C j).weylGroup : ℝ))⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h2, ← Complex.ofReal_mul, Complex.ofReal_inj, mul_left_comm] at h1
  exact mul_left_cancel₀ hn h1

end FurtherProofs.VerlindeVolume

end
