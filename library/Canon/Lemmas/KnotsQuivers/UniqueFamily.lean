/-
The motivic series of a symmetric matrix determines its family of Laurent polynomials.
-/
import Canon.Lemmas.FoamCategories.KnotsQuivers.EfimovFamily

/-!
# The invariants of a symmetric quiver are unique

The motivic series of a symmetric integer matrix is the exponential of exactly one family of integer
Laurent polynomials over `q⁻¹ - q`.

## Main result

* `KnotsQuivers.existsUnique_laurent_motivicSeries_eq_plethysticExp`
-/

noncomputable section

namespace KnotsQuivers

/-- **The family of Laurent polynomials is determined by the matrix**: for a symmetric integer
matrix there is exactly one family, zero at the dimension vector zero, whose exponential over
`q⁻¹ - q` is the motivic series. -/
theorem existsUnique_laurent_motivicSeries_eq_plethysticExp {σ : Type*} [Fintype σ]
    {C : Matrix σ σ ℤ} (hC : C.IsSymm) (ψ : ℕ → RatFunc ℚ →+* RatFunc ℚ)
    (hψ : ∀ s, s ≠ 0 → ψ s RatFunc.X = RatFunc.X ^ s) :
    ∃! Ω : (σ →₀ ℕ) → LaurentPolynomial ℤ, Ω 0 = 0 ∧
      motivicSeries C = plethysticExp ψ RatFunc.X hψ fun d =>
        LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
          (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (Ω d) := by
  classical
  obtain ⟨Ω, hΩ0, hΩ⟩ := exists_laurent_motivicSeries_eq_plethysticExp hC ψ hψ
  refine ⟨Ω, ⟨hΩ0, hΩ⟩, fun Ω' h => ?_⟩
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hψ1 : ∀ x, ψ 1 x = x := fun x => by
    have h1 : ψ 1 = RingHom.id _ := IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial ℚ))
      (Polynomial.ringHom_ext (fun a => DFunLike.congr_fun (Subsingleton.elim
        (((ψ 1).comp (algebraMap (Polynomial ℚ) (RatFunc ℚ))).comp Polynomial.C)
        ((algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp Polynomial.C)) a) (by simp [hψ 1]))
    rw [h1, RingHom.id_apply]
  have hq : (RatFunc.X : RatFunc ℚ)⁻¹ - RatFunc.X ≠ 0 := fun h0 =>
    ratFuncX_pow_ne_one two_ne_zero (by
      linear_combination (-(RatFunc.X : RatFunc ℚ)) * h0 + mul_inv_cancel₀ hX)
  have hinj : Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 RatFunc.X hX)) := by
    have h1 : LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X hX) =
        QuiverSeries.evalAt QuiverSeries.ratFuncX :=
      QuiverSeries.ringHom_ext_T (by simp [QuiverSeries.ratFuncX, QuiverSeries.evalAt_T])
    rw [h1]
    exact QuiverSeries.evalAt_ratFuncX_injective
  have hP : MvPowerSeries.constantCoeff (motivicSeries C) = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change motivicSeries C 0 = 1
    simp [motivicSeries, eulerForm, quadraticForm]
  have h2 := (QuiverSeries.existsUnique_plethysticExp (ψ := ψ) (q := RatFunc.X) hψ hψ1 hq hP).unique
    (y₁ := fun d => LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X hX)
      (Ω' d)) (y₂ := fun d => LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
        (Units.mk0 RatFunc.X hX) (Ω d)) ⟨by simp [h.1], h.2⟩ ⟨by simp [hΩ0], hΩ⟩
  exact funext fun d => hinj (congrFun h2 d)

end KnotsQuivers
