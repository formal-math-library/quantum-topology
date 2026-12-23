import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Identity

/-!
# Peak functions

A real function of several complex variables with positive definite Levi form at a point is near the
point greater than the real part of a holomorphic function, with equality at the point alone. The
holomorphic function is a polynomial of degree two in the coordinates.

## Main results

* `FurtherTheory.Faithful.taylor_lt`: a bound on a segment from the second derivative.
* `FurtherTheory.Faithful.exists_re_lt`: the peak function.
-/

open Filter Set Matrix
open scoped ContDiff Topology ComplexConjugate ComplexOrder

noncomputable section

namespace FurtherTheory.Faithful

variable {m : ℕ}

/-- The real derivative is the sum of the derivatives of the two types. -/
theorem fderiv_eq_dHol_add_dBar {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (z w : E) :
    fderiv ℝ f z w = dHol w f z + dBar w f z := by
  simp only [dHol, dBar, wirtinger]
  module

/-- The derivative of a real function as a complex one. -/
theorem fderiv_ofReal_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {z : E}
    (hf : DifferentiableAt ℝ f z) (w : E) :
    fderiv ℝ (fun y => (f y : ℂ)) z w = fderiv ℝ f z w :=
  congrArg (fun T : E →L[ℝ] ℂ => T w) (Complex.ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv

/-- The Levi form of a function along a vector is its derivative of type `(1, 1)`. -/
theorem dBar_dHol_eq {φ : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ} (hφ : ContDiffAt ℝ ∞ φ z)
    (w : Fin m → ℂ) : dBar w (dHol w fun y => (φ y : ℂ)) z = w ⬝ᵥ levi φ z *ᵥ star w := by
  have hd : ∀ a : Fin m, DifferentiableAt ℝ (dHol (Pi.single a 1) fun y => (φ y : ℂ)) z := fun a =>
    (contDiffAt_wirtinger (contDiffAt_ofReal_comp hφ) _ _).differentiableAt (by simp)
  have h : (dHol w fun y => (φ y : ℂ)) = fun y =>
      ∑ a, w a • dHol (Pi.single a 1) (fun y => (φ y : ℂ)) y := funext fun y => dHol_eq_sum _ _ _
  rw [h]
  refine (wirtinger_sum fun a _ => (hd a).fun_const_smul (w a)).trans
    (Finset.sum_congr rfl fun a _ => ?_)
  rw [wirtinger_const_smul _ (hd a), smul_eq_mul]
  refine congrArg (_ * ·) ((dBar_eq_sum _ _ _).trans (Finset.sum_congr rfl fun c _ => ?_))
  rw [smul_eq_mul, mul_comm]
  rfl

/-- The second derivative of a real function along a vector. -/
theorem fderiv_fderiv_sub {φ : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ} (hφ : ContDiffAt ℝ ∞ φ z)
    (w : Fin m → ℂ) : fderiv ℝ (fun y => fderiv ℝ φ y w) z w -
      2 * (dHol w (dHol w fun y => (φ y : ℂ)) z).re = 2 * (w ⬝ᵥ levi φ z *ᵥ star w).re := by
  set F : (Fin m → ℂ) → ℂ := fun y => (φ y : ℂ) with hF
  have hFs : ContDiffAt ℝ ∞ F z := contDiffAt_ofReal_comp hφ
  have hd : ∀ c : ℂ, DifferentiableAt ℝ (wirtinger c w F) z := fun c =>
    (contDiffAt_wirtinger hFs c w).differentiableAt (by simp)
  have h1 : (fun y => ((fderiv ℝ φ y w : ℝ) : ℂ)) =ᶠ[𝓝 z] fun y => dHol w F y + dBar w F y := by
    filter_upwards [(hφ.of_le (m := 1) (by simp)).eventually (by simp)] with y hy
    rw [← fderiv_ofReal_comp (hy.differentiableAt (by simp)), fderiv_eq_dHol_add_dBar]
  have h2 : DifferentiableAt ℝ (fun y => fderiv ℝ φ y w) z :=
    ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have h3 : dBar w (dBar w F) z = conj (dHol w (dHol w F) z) := by
    have h4 : dBar w F = fun y => conj (dHol w F y) := funext fun y => by
      have := wirtinger_conj Complex.I w F y
      simpa [hF] using this
    rw [h4, dBar, wirtinger_conj, Complex.conj_I]
  have h5 : ((fderiv ℝ (fun y => fderiv ℝ φ y w) z w : ℝ) : ℂ) =
      dHol w (dHol w F) z + conj (dHol w (dHol w F) z) + 2 * dBar w (dHol w F) z := by
    rw [← fderiv_ofReal_comp h2, h1.fderiv_eq, fderiv_eq_dHol_add_dBar, ← h3]
    refine (congrArg₂ (· + ·) (wirtinger_add (hd _) (hd _)) (wirtinger_add (hd _) (hd _))).trans ?_
    rw [wirtinger_comm hFs (-Complex.I) Complex.I]
    ring
  have h6 := congrArg Complex.re h5
  rw [dBar_dHol_eq hφ, Complex.ofReal_re, Complex.add_re, Complex.add_re, Complex.conj_re,
    ← Complex.ofReal_ofNat, Complex.re_ofReal_mul] at h6
  rw [h6]
  ring

/-- A lower bound for the second derivative along a segment gives one for the function. -/
theorem taylor_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {z u : E}
    {s b : ℝ} (hs : 0 < s) (hf : ∀ t ∈ Icc 0 s, ContDiffAt ℝ 2 f (z + t • u))
    (hb : ∀ t ∈ Icc 0 s, b < fderiv ℝ (fderiv ℝ f) (z + t • u) u u) :
    f z + s * fderiv ℝ f z u + s ^ 2 / 2 * b < f (z + s • u) := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z + t • u) u t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const u).const_add z
  have h0 := left_mem_Icc.2 hs.le
  have hs' := right_mem_Icc.2 hs.le
  have h1 : ∀ t ∈ Icc 0 s, HasDerivAt (fun t => fderiv ℝ f (z + t • u) u - t * b)
      (fderiv ℝ (fderiv ℝ f) (z + t • u) u u - b) t := fun t ht => by
    have h2 : HasDerivAt (fun t => fderiv ℝ f (z + t • u))
        (fderiv ℝ (fderiv ℝ f) (z + t • u) u) t :=
      (((hf t ht).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h3 : HasDerivAt (fun t => fderiv ℝ f (z + t • u) u)
        (fderiv ℝ (fderiv ℝ f) (z + t • u) u u) t := by
      simpa using h2.clm_apply (hasDerivAt_const t u)
    simpa using h3.fun_sub ((hasDerivAt_id' t).mul_const b)
  have h2 : ∀ t ∈ Icc 0 s, HasDerivAt (fun t => f (z + t • u) - t * fderiv ℝ f z u - t ^ 2 / 2 * b)
      (fderiv ℝ f (z + t • u) u - t * b - fderiv ℝ f z u) t := fun t ht => by
    have h2 : HasDerivAt (fun t => f (z + t • u)) (fderiv ℝ f (z + t • u) u) t :=
      ((hf t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hline t)
    refine ((h2.fun_sub ((hasDerivAt_id' t).mul_const _)).fun_sub
      ((((hasDerivAt_id' t).fun_pow 2).div_const 2).mul_const b)).congr_deriv ?_
    ring
  have h3 : StrictMonoOn (fun t => fderiv ℝ f (z + t • u) u - t * b) (Icc 0 s) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 s)
      (fun t ht => (h1 t ht).continuousAt.continuousWithinAt) fun t ht => by
        rw [interior_Icc] at ht
        rw [(h1 t (Ioo_subset_Icc_self ht)).deriv]
        exact sub_pos.2 (hb t (Ioo_subset_Icc_self ht))
  have h4 : StrictMonoOn (fun t => f (z + t • u) - t * fderiv ℝ f z u - t ^ 2 / 2 * b) (Icc 0 s) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 s)
      (fun t ht => (h2 t ht).continuousAt.continuousWithinAt) fun t ht => by
        rw [interior_Icc] at ht
        rw [(h2 t (Ioo_subset_Icc_self ht)).deriv]
        have h5 := h3 h0 (Ioo_subset_Icc_self ht) ht.1
        simp only [zero_smul, add_zero, zero_mul, sub_zero] at h5
        exact sub_pos.2 h5
  have h5 := h4 h0 hs' hs
  simp only [zero_smul, add_zero, zero_mul, sub_zero] at h5
  norm_num at h5
  linarith

/-- **Peak functions** of a strictly plurisubharmonic function. -/
theorem exists_re_lt {φ : (Fin m → ℂ) → ℝ} {z₀ : Fin m → ℂ} (hφ : ContDiffAt ℝ ∞ φ z₀)
    (h : (levi φ z₀).PosDef) : ∃ q : (Fin m → ℂ) → ℂ, Differentiable ℂ q ∧ (q z₀).re = φ z₀ ∧
      ∀ᶠ z in 𝓝[≠] z₀, (q z).re < φ z := by
  set F : (Fin m → ℂ) → ℂ := fun y => (φ y : ℂ) with hF
  have hFs : ContDiffAt ℝ ∞ F z₀ := contDiffAt_ofReal_comp hφ
  set A : (Fin m → ℂ) → ℂ := fun w => dHol w F z₀
  set B : (Fin m → ℂ) → ℂ := fun w => dHol w (dHol w F) z₀
  have hA : A = fun w => ∑ a, w a * dHol (Pi.single a 1) F z₀ := funext fun w => dHol_eq_sum _ _ _
  have hB : B = fun w => ∑ b, w b * ∑ a, w a * dHol (Pi.single b 1) (dHol (Pi.single a 1) F) z₀ :=
    funext fun w => by
      have h1 : dHol w F = fun y => ∑ a, w a • dHol (Pi.single a 1) F y :=
        funext fun y => dHol_eq_sum _ _ _
      have hd : ∀ a : Fin m, DifferentiableAt ℝ (dHol (Pi.single a 1) F) z₀ := fun a =>
        (contDiffAt_wirtinger hFs _ _).differentiableAt (by simp)
      refine (dHol_eq_sum _ _ _).trans (Finset.sum_congr rfl fun b _ => congrArg (_ * ·) ?_)
      rw [h1]
      refine (wirtinger_sum fun a _ => (hd a).fun_const_smul (w a)).trans
        (Finset.sum_congr rfl fun a _ => wirtinger_const_smul _ (hd a))
  have hAc : Differentiable ℂ A := by rw [hA]; fun_prop
  have hBc : Differentiable ℂ B := by rw [hB]; fun_prop
  have hAt : ∀ (t : ℝ) w, A (t • w) = t * A w := fun t w => by
    rw [← Complex.coe_smul]
    exact dHol_smul _ _ _ _
  have hBt : ∀ (t : ℝ) w, B (t • w) = t ^ 2 * B w := fun t w => by
    simp only [hB, Finset.mul_sum, Pi.smul_apply, Complex.real_smul]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  refine ⟨fun z => φ z₀ + 2 * A (z - z₀) + B (z - z₀), ?_, ?_, ?_⟩
  · exact ((hAc.comp (differentiable_id.sub_const z₀)).const_mul 2 |>.const_add _).add
      (hBc.comp (differentiable_id.sub_const z₀))
  · simp [hA, hB]
  -- the second derivative of the difference is positive on the unit vectors near the point
  set Q : (Fin m → ℂ) → (Fin m → ℂ) → ℝ := fun y w =>
    fderiv ℝ (fderiv ℝ φ) y w w - 2 * (B w).re with hQ
  have hQc : ∀ u, ContinuousAt (fun p : (Fin m → ℂ) × (Fin m → ℂ) => Q p.1 p.2) (z₀, u) :=
    fun u => by
      have h1 : ContinuousAt (fun p : (Fin m → ℂ) × (Fin m → ℂ) => fderiv ℝ (fderiv ℝ φ) p.1)
          (z₀, u) := ContinuousAt.comp (f := Prod.fst)
        ((hφ.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuousAt
        continuousAt_fst
      exact ((h1.clm_apply continuousAt_snd).clm_apply continuousAt_snd).sub
        (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
          (hBc.continuous.continuousAt.comp continuousAt_snd)))
  have hQ0 : ∀ u ∈ Metric.sphere (0 : Fin m → ℂ) 1, 0 < Q z₀ u := fun u hu => by
    have hu0 : star u ≠ 0 := star_ne_zero.2 (ne_zero_of_mem_unit_sphere ⟨u, hu⟩)
    have h1 := fderiv_fderiv_sub hφ u
    have h2 := (Complex.pos_iff.1 (h.dotProduct_mulVec_pos hu0)).1
    rw [star_star] at h2
    have h3 : fderiv ℝ (fun y => fderiv ℝ φ y u) z₀ u = fderiv ℝ (fderiv ℝ φ) z₀ u u := by
      rw [fderiv_clm_apply ((hφ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
        (differentiableAt_const u)]
      simp
    rw [h3] at h1
    exact (mul_pos two_pos h2).trans_eq h1.symm
  have hev := (isCompact_sphere (0 : Fin m → ℂ) 1).eventually_forall_of_forall_eventually
    (P := fun y u => 0 < Q y u) fun u hu => (hQc u).eventually_const_lt (hQ0 u hu)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hev.and ((hφ.of_le (m := 2) (by decide)).eventually (by decide)))
  refine eventually_nhdsWithin_iff.2 (Filter.mem_of_superset (Metric.ball_mem_nhds z₀ hr)
    fun z hz hne => ?_)
  set s := ‖z - z₀‖ with hs
  have hs0 : 0 < s := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set u : Fin m → ℂ := s⁻¹ • (z - z₀) with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs0.ne']
  have hsu : z - z₀ = s • u := by rw [hu, smul_inv_smul₀ hs0.ne']
  have hmem : ∀ t ∈ Icc 0 s, z₀ + t • u ∈ Metric.ball z₀ r := fun t ht => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, hu1, mul_one, Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt (mem_ball_iff_norm.1 hz)
  have h1 := taylor_lt hs0 (fun t ht => (hball _ (hmem t ht)).2) fun t ht =>
    sub_pos.1 ((hball _ (hmem t ht)).1 u (mem_sphere_zero_iff_norm.2 hu1))
  have h2 : (A u).re = fderiv ℝ φ z₀ u / 2 := by
    have hd := hφ.differentiableAt (by simp)
    show (dHol u F z₀).re = _
    rw [dHol, wirtinger, fderiv_ofReal_comp hd, fderiv_ofReal_comp hd]
    simp [div_eq_inv_mul]
  rw [← hsu, add_sub_cancel] at h1
  refine lt_of_eq_of_lt ?_ h1
  have h3 : φ z₀ + 2 * A (z - z₀) + B (z - z₀) =
      φ z₀ + (2 * s : ℝ) * A u + (s ^ 2 : ℝ) * B u := by
    rw [hsu, hAt, hBt]
    push_cast
    ring
  refine (congrArg Complex.re h3).trans ?_
  rw [Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, h2]
  ring

end FurtherTheory.Faithful
