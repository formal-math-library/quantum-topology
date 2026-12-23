/-
The angle of a map of the plane which keeps the disc, on the circle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Marking
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Lifting a map of the circle

An orientation-preserving diffeomorphism of the plane which keeps the closed unit disc turns the
point of angle `x` of the circle to that of angle `x + h x`, where `h` is smooth and periodic and
`1 + h'` is positive.

## Main results

* `HandleCalculus.Gamma4.exists_circle_lift`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology ComplexConjugate

namespace HandleCalculus.Gamma4

/-- The determinant of a linear map of the plane read on a vector and its quarter turn. -/
theorem det_mul_normSq (D : ℂ →ₗ[ℝ] ℂ) (u : ℂ) :
    LinearMap.det D * Complex.normSq u = (conj (D u) * D (Complex.I * u)).im := by
  have hdet : LinearMap.det D = (D 1).re * (D Complex.I).im - (D Complex.I).re * (D 1).im := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  have h1 : D u = u.re • D 1 + u.im • D Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [Complex.real_smul, Complex.re_add_im]
  have h2 : D (Complex.I * u) = (-u.im) • D 1 + u.re • D Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [hdet, h1, h2, Complex.normSq_apply]
  simp only [map_add, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, Complex.conj_re, Complex.conj_im, smul_eq_mul]
  ring

/-- A map of the plane which keeps the closed disc keeps the circle. -/
theorem norm_apply_eq_one_iff {θ : ℂ ≃ₘ[ℝ] ℂ}
    (hD : θ '' closedBall (0 : ℂ) 1 = closedBall 0 1) (x : ℂ) : ‖θ x‖ = 1 ↔ ‖x‖ = 1 := by
  have h : θ '' sphere (0 : ℂ) 1 = sphere 0 1 := by
    rw [← frontier_closedBall (0 : ℂ) one_ne_zero]
    exact (θ.toHomeomorph.image_frontier (closedBall 0 1)).trans (congrArg frontier hD)
  rw [← mem_sphere_zero_iff_norm, ← mem_sphere_zero_iff_norm (a := x)]
  conv_lhs => rw [← h]
  exact (EquivLike.injective θ).mem_set_image

/-- **The lift of a map of the circle.** -/
theorem exists_circle_lift (θ : ℂ ≃ₘ[ℝ] ℂ)
    (hpos : ∀ x, 0 < LinearMap.det ((fderiv ℝ θ x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ))
    (hD : θ '' closedBall (0 : ℂ) 1 = closedBall 0 1) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ Periodic h (2 * Real.pi) ∧ (∀ x, 0 < 1 + deriv h x) ∧
      ∀ x : ℝ, θ (Complex.exp (x * Complex.I)) = Complex.exp ((x + h x : ℝ) * Complex.I) := by
  set e : ℝ → ℂ := fun x => Complex.exp (x * Complex.I)
  have hed : ∀ x : ℝ, HasDerivAt e (Complex.I * e x) x := fun x => by
    simpa [e, mul_comm] using (((hasDerivAt_id x).ofReal_comp).mul_const Complex.I).cexp
  have hec : ContDiff ℝ ∞ e :=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff).mul contDiff_const)
  have he1 : ∀ x, ‖e x‖ = 1 := fun x => Complex.norm_exp_ofReal_mul_I x
  have hθ1 : ∀ x, ‖θ (e x)‖ = 1 := fun x => (norm_apply_eq_one_iff hD _).2 (he1 x)
  have hθd : ∀ p, HasFDerivAt θ (fderiv ℝ θ p) p := fun p =>
    (θ.contDiff.differentiable (by simp) p).hasFDerivAt
  set γ : ℝ → ℂ := fun x => θ (e x)
  have hγd : ∀ x, HasDerivAt γ (fderiv ℝ θ (e x) (Complex.I * e x)) x := fun x =>
    (hθd (e x)).comp_hasDerivAt x (hed x)
  set ν : ℝ → ℝ := fun x => (conj (γ x) * fderiv ℝ θ (e x) (Complex.I * e x)).im
  -- along the circle the velocity is tangent
  have htan : ∀ x, fderiv ℝ θ (e x) (Complex.I * e x) = γ x * (ν x * Complex.I) := fun x => by
    set d := fderiv ℝ θ (e x) (Complex.I * e x)
    have h0 : (conj (γ x) * d).re = 0 := by
      have h1 := (hγd x).norm_sq
      have h2 : (fun y => ‖γ y‖ ^ 2) = fun _ => (1 : ℝ) := funext fun y => by simp [γ, hθ1]
      rw [h2] at h1
      have h3 := h1.unique (hasDerivAt_const x (1 : ℝ))
      simp only [Complex.inner, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h3
      simpa [mul_comm] using h3
    have hγ : γ x * conj (γ x) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp [γ, hθ1]
    calc d = γ x * conj (γ x) * d := by rw [hγ, one_mul]
      _ = γ x * (((0 : ℝ) : ℂ) + ν x * Complex.I) := by
        rw [mul_assoc, ← h0]
        exact congrArg (γ x * ·) (Complex.re_add_im _).symm
      _ = γ x * (ν x * Complex.I) := by simp
  -- the velocity is positive, as the disc is kept
  have hν : ∀ x, 0 < ν x := fun x => by
    set u := e x
    set v := fderiv ℝ θ u u
    have hline : HasDerivAt (fun r : ℝ => θ ((r : ℂ) * u)) v 1 := by
      have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * u) u 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).ofReal_comp).mul_const u
      exact (hθd u).comp_hasDerivAt_of_eq 1 h1 (by simp)
    have hge : 0 ≤ (conj (γ x) * v).re := by
      have h2 := hline.norm_sq
      have h3 := (hasDerivAt_iff_tendsto_slope.1 h2).mono_left
        (nhdsWithin_mono _ (show Iio (1 : ℝ) ⊆ {(1 : ℝ)}ᶜ from fun t ht => ne_of_lt ht))
      have h4 : 0 ≤ 2 * inner ℝ (θ (((1 : ℝ) : ℂ) * u)) v := by
        refine ge_of_tendsto h3 ?_
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
        have hle : ‖θ ((t : ℂ) * u)‖ ≤ 1 := mem_closedBall_zero_iff.1 <| hD.subset <|
          mem_image_of_mem θ <| mem_closedBall_zero_iff.2 <| by
            rw [norm_mul, Complex.norm_real, he1, mul_one, Real.norm_of_nonneg ht.1.le]
            exact ht.2.le
        rw [slope_def_field, show θ (((1 : ℝ) : ℂ) * u) = γ x by simp [γ, u],
          show ‖γ x‖ = 1 from hθ1 x, one_pow]
        exact div_nonneg_of_nonpos (by nlinarith [norm_nonneg (θ ((t : ℂ) * u))])
          (by linarith [ht.2])
      have h5 : inner ℝ (θ (((1 : ℝ) : ℂ) * u)) v = (conj (γ x) * v).re := by
        simp [Complex.inner, γ, u, mul_comm]
      linarith
    have hdet := det_mul_normSq ((fderiv ℝ θ u : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) u
    rw [Complex.normSq_eq_norm_sq, he1, one_pow, mul_one] at hdet
    have hkey : (conj v * fderiv ℝ θ u (Complex.I * u)).im = (conj (γ x) * v).re * ν x := by
      rw [htan x]
      simp [Complex.mul_re, Complex.mul_im]
      ring
    have hp : 0 < (conj (γ x) * v).re * ν x := by
      rw [← hkey]
      have := hpos u
      rwa [hdet] at this
    exact pos_of_mul_pos_right hp hge
  have hνc : ContDiff ℝ ∞ ν := by
    have h1 : ContDiff ℝ ∞ fun x => fderiv ℝ θ (e x) (Complex.I * e x) :=
      (((θ.contDiff.fderiv_right (m := ∞) (by simp)).comp hec).clm_apply
        (contDiff_const.mul hec))
    exact Complex.imCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp
      (θ.contDiff.comp hec)).mul h1)
  -- the angle
  set φ : ℝ → ℝ := fun x => (γ 0).arg + ∫ y in (0 : ℝ)..x, ν y
  have hφd : ∀ x, HasDerivAt φ (ν x) x := fun x =>
    ((hνc.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add _
  have hφc : ContDiff ℝ ∞ φ := by
    refine contDiff_infty_iff_deriv.2 ⟨fun x => (hφd x).differentiableAt, ?_⟩
    rwa [show deriv φ = ν from funext fun x => (hφd x).deriv]
  have hlift : ∀ x, γ x = Complex.exp (φ x * Complex.I) := fun x => by
    have hq : ∀ y, HasDerivAt (fun y => γ y * Complex.exp (-(φ y * Complex.I))) 0 y := fun y => by
      refine ((hγd y).fun_mul (((hφd y).ofReal_comp.mul_const Complex.I).neg.cexp)).congr_deriv ?_
      rw [htan y]
      ring
    have hc := is_const_of_deriv_eq_zero (fun y => (hq y).differentiableAt)
      (fun y => (hq y).deriv) x 0
    have h0 : γ 0 * Complex.exp (-(φ 0 * Complex.I)) = 1 := by
      have hn := Complex.norm_mul_exp_arg_mul_I (γ 0)
      rw [show ‖γ 0‖ = 1 from hθ1 0, Complex.ofReal_one, one_mul] at hn
      rw [show φ 0 = (γ 0).arg by simp [φ]]
      conv_lhs => arg 1; rw [← hn]
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [h0] at hc
    calc γ x = γ x * Complex.exp (-(φ x * Complex.I)) * Complex.exp (φ x * Complex.I) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = Complex.exp (φ x * Complex.I) := by rw [hc, one_mul]
  have hmono : StrictMono φ := strictMono_of_hasDerivAt_pos hφd hν
  have hper : ∀ x, φ (x + 2 * Real.pi) = φ x + 2 * Real.pi := by
    have hνper : ∀ x, ν (x + 2 * Real.pi) = ν x := fun x => by
      have : e (x + 2 * Real.pi) = e x := by
        simp only [e, Complex.ofReal_add, add_mul, Complex.exp_add]
        simp [Complex.exp_two_pi_mul_I]
      simp only [ν, γ, this]
    have hconst : ∀ x, φ (x + 2 * Real.pi) - φ x = φ (2 * Real.pi) - φ 0 := fun x => by
      have hd : ∀ y, HasDerivAt (fun y => φ (y + 2 * Real.pi) - φ y) 0 y := fun y => by
        refine (((hφd (y + 2 * Real.pi)).comp_add_const y (2 * Real.pi)).fun_sub
          (hφd y)).congr_deriv ?_
        rw [hνper, sub_self]
      simpa using is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
        (fun y => (hd y).deriv) x 0
    obtain ⟨n, hn⟩ : ∃ n : ℤ, φ (2 * Real.pi) - φ 0 = n * (2 * Real.pi) := by
      have : Complex.exp ((φ (2 * Real.pi) : ℂ) * Complex.I) =
          Complex.exp ((φ 0 : ℂ) * Complex.I) := by
        rw [← hlift, ← hlift]
        simp [γ, e, Complex.exp_two_pi_mul_I]
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 this
      refine ⟨n, ?_⟩
      have := congrArg Complex.im hn
      simp at this
      linarith
    have hn0 : 0 < φ (2 * Real.pi) - φ 0 := sub_pos.2 (hmono (by positivity))
    rw [hn] at hn0
    have hn1 : (0 : ℤ) < n := by
      have := (pos_iff_pos_of_mul_pos hn0).2 (by positivity)
      exact_mod_cast this
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
    · intro x
      have := hconst x
      rw [hn] at this
      push_cast at this
      linarith
    · exfalso
      have h2' : (2 : ℝ) ≤ n := by exact_mod_cast h2
      obtain ⟨y, hy, hy'⟩ := intermediate_value_Ioo (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
        hφc.continuous.continuousOn (show φ 0 + 2 * Real.pi ∈ Ioo (φ 0) (φ (2 * Real.pi)) by
          constructor <;> nlinarith [Real.pi_pos])
      have he : e y = e 0 := by
        refine EquivLike.injective θ ((hlift y).trans ?_)
        rw [hy', show θ (e 0) = _ from hlift 0, Complex.ofReal_add, add_mul, Complex.exp_add]
        simp [Complex.exp_two_pi_mul_I]
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
      have hm' : y = m * (2 * Real.pi) := by
        have := congrArg Complex.im hm
        simp at this
        linarith
      have h0m : (0 : ℤ) < m := by
        have := (pos_iff_pos_of_mul_pos (hm' ▸ hy.1)).2 (by positivity)
        exact_mod_cast this
      have : (1 : ℝ) ≤ m := by exact_mod_cast h0m
      nlinarith [hy.2, Real.pi_pos]
  refine ⟨fun x => φ x - x, hφc.sub contDiff_id, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · show φ (x + 2 * Real.pi) - (x + 2 * Real.pi) = φ x - x
    rw [hper]
    ring
  · rw [((hφd x).fun_sub (hasDerivAt_id' x)).deriv]
    linarith [hν x]
  · show γ x = _
    rw [hlift x, add_sub_cancel]

end HandleCalculus.Gamma4

end
