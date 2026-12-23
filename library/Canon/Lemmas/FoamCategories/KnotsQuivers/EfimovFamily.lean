/-
Efimov's theorem for a symmetric integer matrix, as a factorisation of the motivic series.
-/
import Canon.Algebra.BigOperators.QPochhammer
import Canon.KnotsQuivers.MotivicSeries
import Canon.Lemmas.KnotsQuivers.NormalForm
import Canon.Lemmas.QuiverSeries.Efimov
import Canon.Lemmas.QuiverSeries.PlethysticExp

/-!
# The motivic series of a symmetric integer matrix

For every symmetric integer matrix the motivic series is the exponential of a family of integer
Laurent polynomials over `q⁻¹ - q`; a matrix has the series of any other with the same
symmetrisation.
-/

noncomputable section

namespace KnotsQuivers

open QuiverSeries (evalAt ratFuncX IsMotivic)

/-- The series depends only on the sum of the matrix and its transpose. -/
theorem motivicSeries_congr {σ : Type*} [Fintype σ] {C C' : Matrix σ σ ℤ}
    (h : C + C.transpose = C' + C'.transpose) : motivicSeries C = motivicSeries C' := by
  funext d
  have hq : quadraticForm C d = quadraticForm C' d := by
    have e : ∀ D : Matrix σ σ ℤ,
        quadraticForm (D + D.transpose) d = quadraticForm D d + quadraticForm D d := fun D => by
      unfold quadraticForm
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.mulVec_transpose]
      congr 1
      rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]
    have e' := (e C).symm.trans ((congrArg (quadraticForm · d) h).trans (e C'))
    omega
  simp only [motivicSeries, eulerForm, hq]

/-- Two endomorphisms of `ℚ(q)` agreeing at `q` are equal. -/
private theorem ringHom_ext_ratFuncX {f g : RatFunc ℚ →+* RatFunc ℚ}
    (h : f RatFunc.X = g RatFunc.X) : f = g := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial ℚ)) (Polynomial.ringHom_ext
    (fun a => ?_) (by simpa using h))
  exact DFunLike.congr_fun (Subsingleton.elim
    ((f.comp (algebraMap (Polynomial ℚ) (RatFunc ℚ))).comp Polynomial.C)
    ((g.comp (algebraMap (Polynomial ℚ) (RatFunc ℚ))).comp Polynomial.C)) a

/-- Efimov's theorem, for a symmetric integer matrix with entries of either sign: the series is
the exponential of integer Laurent polynomials over `q⁻¹ - q`. -/
theorem exists_laurent_motivicSeries_eq_plethysticExp {σ : Type*} [Fintype σ] [DecidableEq σ]
    {C : Matrix σ σ ℤ} (hC : C.IsSymm) (ψ : ℕ → RatFunc ℚ →+* RatFunc ℚ)
    (hψ : ∀ s, s ≠ 0 → ψ s RatFunc.X = RatFunc.X ^ s) :
    ∃ Ω : (σ →₀ ℕ) → LaurentPolynomial ℤ, Ω 0 = 0 ∧
      motivicSeries C = plethysticExp ψ RatFunc.X hψ fun d =>
        LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
          (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (Ω d) := by
  have hinj := QuiverSeries.evalAt_ratFuncX_injective
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hev : ∀ p, LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero) p = evalAt ratFuncX p := fun p =>
    DFunLike.congr_fun (QuiverSeries.ringHom_ext_T (f := LaurentPolynomial.eval₂
      (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))
      (by simp [ratFuncX, QuiverSeries.evalAt_T])) p
  set P := MvPowerSeries.rescale (fun _ : σ => (RatFunc.X : RatFunc ℚ)⁻¹) (motivicSeries C) with hP
  have hM : IsMotivic ratFuncX (fun i j => C i j) P := by
    refine QuiverSeries.isMotivic_of_coeff _
      (fun n hn => QuiverSeries.pow_ne_one_of_injective hinj hn) (fun i j => hC.apply j i) fun d => ?_
    rw [hP, MvPowerSeries.coeff_rescale, coeff_motivicSeries, Finsupp.prod_fintype _ _ (by simp),
      Finset.prod_pow_eq_pow_sum, inv_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ hX),
      mul_one, Units.val_zpow_eq_zpow_val, Units.val_neg]
    congr 1
    · congr 1
      simp only [quadraticForm, QuiverSeries.quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [QuiverSeries.qFactorial, qPochhammerSelf, ← Finset.Ico_add_one_right_eq_Icc,
        Finset.prod_Ico_eq_prod_range]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← pow_mul, add_comm 1 k]
      rfl
  have hψ1 : ∀ x, ψ 1 x = x := fun x =>
    DFunLike.congr_fun (ringHom_ext_ratFuncX (g := RingHom.id _) (by simp [hψ 1])) x
  have hψψ : ∀ s t x, s ≠ 0 → t ≠ 0 → ψ s (ψ t x) = ψ (s * t) x := fun s t x hs ht =>
    DFunLike.congr_fun (ringHom_ext_ratFuncX (f := (ψ s).comp (ψ t))
      (by simp [hψ, hs, ht, ← pow_mul])) x
  have hq : (RatFunc.X : RatFunc ℚ)⁻¹ - RatFunc.X ≠ 0 := by
    rw [sub_ne_zero]
    intro h0
    apply ratFuncX_pow_ne_one two_ne_zero
    rw [sq]; nth_rw 1 [← h0]; exact inv_mul_cancel₀ hX
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := QuiverSeries.existsUnique_plethysticExp (ψ := ψ)
    (q := RatFunc.X) hψ hψ1 hq hM.constantCoeff
  have hint : ∀ d, ∃ Ω : LaurentPolynomial ℤ, F d = evalAt ratFuncX Ω := fun d => by
    rcases eq_or_ne d 0 with rfl | hd
    · exact ⟨0, by rw [hF0, map_zero]⟩
    · exact hM.laurentPolynomial_of_plethysticExp hinj hψψ hψ1 hψ hF hd
  choose Ω hΩ using hint
  refine ⟨fun d => if d = 0 then 0 else LaurentPolynomial.T (d.degree : ℤ) * Ω d, if_pos rfl, ?_⟩
  have h := congrArg (MvPowerSeries.rescale fun _ => (RatFunc.X : RatFunc ℚ)) hF
  rw [hP, MvPowerSeries.rescale_rescale, QuiverSeries.rescale_plethysticExp _ hψ,
    show (fun _ : σ => (RatFunc.X : RatFunc ℚ)⁻¹) * (fun _ => RatFunc.X) = 1 from
      funext fun _ => inv_mul_cancel₀ hX, MvPowerSeries.rescale_one, RingHom.id_apply] at h
  rw [h]
  congr 1
  funext d
  rcases eq_or_ne d 0 with rfl | hd
  · simp [hF0]
  · simp only [if_neg hd]
    rw [map_mul, hev, hev, ← hΩ, QuiverSeries.evalAt_T]
    simp [ratFuncX]

end KnotsQuivers
