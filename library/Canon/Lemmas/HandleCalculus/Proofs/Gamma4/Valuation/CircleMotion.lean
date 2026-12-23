/-
Isotopies of the plane which keep the unit circle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.CircleLift
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.CapMotion
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Straighten
import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph

/-!
# Maps of the disc are isotopic to the identity

An orientation-preserving diffeomorphism of the plane which keeps the closed disc agrees near the
disc with the end of an isotopy which keeps the circle and rests outside any given larger disc:
the angle is twisted in, the map is straightened near the circle, and the rest happens inside.

## Main results

* `HandleCalculus.Gamma4.exists_circle_motion`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-- A smooth family of bijections of the plane with injective differentials. -/
theorem exists_plane_path {f : ℝ → ℂ → ℂ} (hf : ContDiff ℝ ∞ fun q : ℝ × ℂ => f q.1 q.2)
    (hbij : ∀ t, Bijective (f t)) (hd : ∀ t z, Injective (fderiv ℝ (f t) z)) :
    ∃ Θ : ℝ → ℂ ≃ₘ[ℝ] ℂ, ContDiff ℝ ∞ (fun q : ℝ × ℂ => Θ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℂ => (Θ q.1).symm q.2) ∧ ∀ t z, Θ t z = f t z := by
  set F : ℝ × ℂ → ℝ × ℂ := fun q => (q.1, f q.1 q.2)
  have hFb : Bijective F := ⟨fun a b e => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj e
      rw [h1] at h2
      exact Prod.ext h1 ((hbij _).1 h2),
    fun b => ⟨(b.1, (Equiv.ofBijective _ (hbij b.1)).symm b.2),
      Prod.ext rfl ((Equiv.ofBijective _ (hbij b.1)).apply_symm_apply b.2)⟩⟩
  have hFd : ∀ q, Injective (fderiv ℝ F q) := fun ⟨t, z⟩ => by
    have hD := (hf.differentiable (by simp) (t, z)).hasFDerivAt
    have hd' : HasFDerivAt F ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (fderiv ℝ (fun q : ℝ × ℂ => f q.1 q.2) (t, z))) (t, z) := hasFDerivAt_fst.prodMk hD
    have he : fderiv ℝ (f t) z = (fderiv ℝ (fun q : ℝ × ℂ => f q.1 q.2) (t, z)).comp
        (ContinuousLinearMap.inr ℝ ℝ ℂ) := (hD.comp z (hasFDerivAt_prodMk_right t z)).fderiv
    rw [hd'.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 hv
    have hv' : v = (0, v.2) := Prod.ext h1 rfl
    rw [hv'] at h2 ⊢
    have h3 : fderiv ℝ (f t) z v.2 = fderiv ℝ (f t) z 0 := by
      rw [map_zero, he]
      exact h2
    rw [hd t z h3]
    rfl
  obtain ⟨Θ, hΘ⟩ := Canon.exists_diffeomorph_of_bijective (contDiff_fst.prodMk hf) hFb hFd
  have hinv : ∀ t z, f t (Θ.symm (t, z)).2 = z := fun t z => by
    have h := (congrFun hΘ (Θ.symm (t, z))).symm
    rw [Θ.apply_symm_apply] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rwa [h1] at h2
  let Φ : ℝ → ℂ ≃ₘ[ℝ] ℂ := fun t =>
    { toFun := f t
      invFun := fun z => (Θ.symm (t, z)).2
      left_inv := fun z => (hbij t).1 (hinv t (f t z))
      right_inv := hinv t
      contMDiff_toFun := (hf.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun :=
        (contDiff_snd.comp (Θ.symm.contDiff.comp (contDiff_const.prodMk contDiff_id))).contMDiff }
  exact ⟨Φ, hf, contDiff_snd.comp Θ.symm.contDiff, fun t z => rfl⟩

/-- The members of a path of maps of the plane from the identity preserve the orientation. -/
theorem det_pos_of_plane_path {Θ : ℝ → ℂ ≃ₘ[ℝ] ℂ}
    (hΘ : ContDiff ℝ ∞ fun q : ℝ × ℂ => Θ q.1 q.2) (h0 : ∀ x, Θ 0 x = x) (t : ℝ) (x : ℂ) :
    0 < LinearMap.det ((fderiv ℝ (Θ t) x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := by
  set D : ℝ → ℝ := fun u => LinearMap.det ((fderiv ℝ (Θ u) x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
  have hc : Continuous D := ContinuousLinearMap.continuous_det.comp
    (ContDiff.fderiv (f := fun u => ⇑(Θ u)) (g := fun _ => x) (m := (∞ : ℕ∞ω)) (n := 0)
      hΘ contDiff_const (by simp)).continuous
  have hne : ∀ u, D u ≠ 0 := fun u h => by
    have h2 : fderiv ℝ ((Θ u).symm ∘ Θ u) x =
        (fderiv ℝ (Θ u).symm (Θ u x)).comp (fderiv ℝ (Θ u) x) :=
      fderiv_comp x ((Θ u).symm.contDiff.differentiable (by simp) _)
        ((Θ u).contDiff.differentiable (by simp) _)
    rw [show ((Θ u).symm ∘ Θ u : ℂ → ℂ) = id from funext (Θ u).symm_apply_apply, fderiv_id] at h2
    have h3 := congrArg (fun L : ℂ →L[ℝ] ℂ => LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)) h2
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.coe_id, LinearMap.det_id] at h3
    rw [show LinearMap.det ((fderiv ℝ (Θ u) x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = 0 from h, mul_zero] at h3
    exact one_ne_zero h3
  have hD0 : D 0 = 1 := by
    show LinearMap.det ((fderiv ℝ (Θ 0) x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = 1
    rw [show (Θ 0 : ℂ → ℂ) = id from funext h0, fderiv_id]
    simp
  by_contra hx
  obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ 0)
    hc.continuousOn (show (0 : ℝ) ∈ Icc (D t) (D 0) from ⟨not_lt.1 hx, hD0 ▸ zero_le_one⟩)
  exact hne u hu

/-- A periodic function of the angle is smooth off the origin. -/
theorem contDiffAt_periodic_arg {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hp : Periodic h (2 * Real.pi)) {z₀ : ℂ} (hz : z₀ ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℂ => h z.arg) z₀ := by
  have h1 : z₀ / z₀ ∈ Complex.slitPlane := by simp [div_self hz, Complex.slitPlane]
  have hc : ContDiffAt ℝ ∞ (fun z : ℂ => h (z₀.arg + (Complex.log (z / z₀)).im)) z₀ := by
    refine hh.contDiffAt.comp z₀ (contDiffAt_const.add ?_)
    exact Complex.imCLM.contDiff.contDiffAt.comp z₀
      (((Complex.contDiffAt_log (n := ∞) h1).restrict_scalars ℝ).comp (f := fun z : ℂ => z / z₀)
        z₀ (contDiffAt_id.div_const z₀))
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with z hz'
  rw [Complex.log_im]
  have e : ((z₀ * (z / z₀)).arg : Real.Angle) = (z₀.arg : Real.Angle) + (z / z₀).arg :=
    Complex.arg_mul_coe_angle hz (div_ne_zero hz' hz)
  rw [mul_div_cancel₀ z hz, ← Real.Angle.coe_add] at e
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 e
  have e' : z.arg = z₀.arg + (z / z₀).arg + k * (2 * Real.pi) := by linarith
  rw [e', hp.int_mul k]

/-- The angle of a point of a ray is that of the ray, up to whole turns. -/
theorem periodic_arg_polar {h : ℝ → ℝ} (hp : Periodic h (2 * Real.pi)) {r : ℝ} (hr : 0 < r)
    (x : ℝ) : h ((r : ℂ) * Complex.exp (x * Complex.I)).arg = h x := by
  rw [Complex.arg_real_mul _ hr]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, x = (Complex.exp (x * Complex.I)).arg + k * (2 * Real.pi) := by
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (show ((Complex.exp (x * Complex.I)).arg : Real.Angle) = (x : Real.Angle) by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        exact Complex.arg_cos_add_sin_mul_I_coe_angle (x : Real.Angle))
    exact ⟨-k, by push_cast; linarith⟩
  conv_rhs => rw [hk, hp.int_mul k]

/-- **Twisting the angle.** A periodic change of angle is brought in by an isotopy of the plane
which keeps the moduli. -/
theorem exists_twist_path {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hp : Periodic h (2 * Real.pi))
    (hd : ∀ x, 0 < 1 + deriv h x) {R : ℝ} (hR : 1 < R) :
    ∃ T : ℝ → ℂ ≃ₘ[ℝ] ℂ, ContDiff ℝ ∞ (fun q : ℝ × ℂ => T q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℂ => (T q.1).symm q.2) ∧ (∀ z, T 0 z = z) ∧
      (∀ t z, ‖T t z‖ = ‖z‖) ∧ (∀ t (z : ℂ), R ≤ ‖z‖ → T t z = z) ∧
      ∀ x : ℝ, T 1 (Complex.exp (x * Complex.I)) = Complex.exp ((x + h x : ℝ) * Complex.I) := by
  let σ : ℝ → ℝ := fun s => Real.smoothTransition (4 * (s - 1 / 4) / 3) *
    Real.smoothTransition ((R ^ 2 - s) / (R ^ 2 - 1))
  have hσ : ContDiff ℝ ∞ σ := (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hσ01 : ∀ s, 0 ≤ σ s ∧ σ s ≤ 1 := fun s =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hσ0 : ∀ s, s ≤ 1 / 4 → σ s = 0 := fun s hs => by
    exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos (by linarith)) _
  have hσR : ∀ s, R ^ 2 ≤ s → σ s = 0 := fun s hs => by
    simp [σ, Real.smoothTransition.zero_of_nonpos (show (R ^ 2 - s) / (R ^ 2 - 1) ≤ 0 from
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith))]
  have hσ1 : σ 1 = 1 := by
    simp only [σ]
    rw [show (4 : ℝ) * (1 - 1 / 4) / 3 = 1 by norm_num,
      div_self (show R ^ 2 - 1 ≠ 0 by nlinarith)]
    simp
  set F : ℝ → ℂ → ℝ := fun t z => Real.smoothTransition t * σ (‖z‖ ^ 2) * h z.arg
  have hF : ContDiff ℝ ∞ fun q : ℝ × ℂ => F q.1 q.2 := by
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    by_cases hq : q.2 = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hev : ∀ᶠ p : ℝ × ℂ in 𝓝 q, ‖p.2‖ < 1 / 2 :=
        (continuous_norm.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
          (by simp [hq])
      filter_upwards [hev] with p hp'
      simp [F, hσ0 (‖p.2‖ ^ 2) (by nlinarith [norm_nonneg p.2])]
    · exact ((Real.smoothTransition.contDiff.comp contDiff_fst).contDiffAt.mul
        ((hσ.comp ((contDiff_norm_sq ℝ).comp contDiff_snd)).contDiffAt)).mul
          ((contDiffAt_periodic_arg hh hp hq).comp q contDiff_snd.contDiffAt)
  set f : ℝ → ℂ → ℂ := fun t z => z * Complex.exp (F t z * Complex.I)
  have hf : ContDiff ℝ ∞ fun q : ℝ × ℂ => f q.1 q.2 := contDiff_snd.mul
    (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hF).mul contDiff_const))
  have hnorm : ∀ t z, ‖f t z‖ = ‖z‖ := fun t z => by
    simp [f, Complex.norm_exp_ofReal_mul_I]
  -- on the circle of radius `r` the angle is changed by a degree one increasing map
  set ψ : ℝ → ℝ → ℝ → ℝ := fun t r x => x + Real.smoothTransition t * σ (r ^ 2) * h x
  have hpolar : ∀ t r x : ℝ, 0 < r → f t ((r : ℂ) * Complex.exp (x * Complex.I)) =
      (r : ℂ) * Complex.exp ((ψ t r x : ℝ) * Complex.I) := fun t r x hr => by
    simp only [f, F, periodic_arg_polar hp hr]
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg hr.le, mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [ψ]
    push_cast
    ring
  have hψd : ∀ t r x, ∃ d > 0, HasDerivAt (ψ t r) d x := fun t r x => by
    refine ⟨1 + Real.smoothTransition t * σ (r ^ 2) * deriv h x, ?_,
      (hasDerivAt_id' x).fun_add (((hh.differentiable (by simp) x).hasDerivAt).const_mul _)⟩
    have h0 : 0 ≤ Real.smoothTransition t * σ (r ^ 2) :=
      mul_nonneg (Real.smoothTransition.nonneg _) (hσ01 _).1
    have h1 : Real.smoothTransition t * σ (r ^ 2) ≤ 1 :=
      mul_le_one₀ (Real.smoothTransition.le_one _) (hσ01 _).1 (hσ01 _).2
    rcases h0.lt_or_eq with h | h
    · nlinarith [mul_pos h (hd x)]
    · rw [← h]; norm_num
  have hψm : ∀ t r, StrictMono (ψ t r) := fun t r => strictMono_of_hasDerivAt_pos
    (fun x => (hψd t r x).choose_spec.2) fun x => (hψd t r x).choose_spec.1
  have hψp : ∀ t r x (k : ℤ), ψ t r (x + k * (2 * Real.pi)) = ψ t r x + k * (2 * Real.pi) :=
    fun t r x k => by simp only [ψ, hp.int_mul k x]; ring
  have hbij : ∀ t, Bijective (f t) := fun t => by
    refine ⟨fun z z' e => ?_, fun w => ?_⟩
    · have hn : ‖z‖ = ‖z'‖ := by rw [← hnorm t z, e, hnorm]
      rcases eq_or_ne z 0 with rfl | hz
      · rw [norm_zero] at hn
        exact (norm_eq_zero.1 hn.symm).symm
      have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
      have e1 := e
      rw [← Complex.norm_mul_exp_arg_mul_I z, ← Complex.norm_mul_exp_arg_mul_I z', ← hn,
        hpolar t _ _ hr, hpolar t _ _ hr] at e1
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
        (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') e1)
      have hk' : ψ t ‖z‖ z.arg = ψ t ‖z‖ (z'.arg + k * (2 * Real.pi)) := by
        have h' := congrArg Complex.im hk
        simp at h'
        rw [hψp]
        linarith
      rw [← Complex.norm_mul_exp_arg_mul_I z, ← Complex.norm_mul_exp_arg_mul_I z', hn,
        (hψm t ‖z‖).injective hk', Complex.ofReal_add, add_mul, Complex.exp_add]
      congr 1
      rw [mul_right_eq_self₀]
      left
      push_cast
      rw [show (k : ℂ) * (2 * Real.pi) * Complex.I = k * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    · rcases eq_or_ne w 0 with rfl | hw
      · exact ⟨0, by simp [f]⟩
      have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
      obtain ⟨x, hx⟩ : ∃ x, ψ t ‖w‖ x = w.arg := by
        obtain ⟨M, hM⟩ : ∃ M, ∀ x, |h x| ≤ M := by
          obtain ⟨y, -, hy⟩ := isCompact_Icc.exists_isMaxOn
            (nonempty_Icc.2 (show (0 : ℝ) ≤ 2 * Real.pi by positivity))
            (hh.continuous.abs.continuousOn)
          refine ⟨|h y|, fun x => ?_⟩
          obtain ⟨x', hx', e⟩ := hp.exists_mem_Ico₀ (by positivity) x
          rw [e]
          exact hy (Ico_subset_Icc_self hx')
        have hb : ∀ x, |ψ t ‖w‖ x - x| ≤ M := fun x => by
          simp only [ψ, add_sub_cancel_left, abs_mul]
          refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hM x)
          rw [abs_of_nonneg (Real.smoothTransition.nonneg _), abs_of_nonneg (hσ01 _).1]
          exact mul_le_one₀ (Real.smoothTransition.le_one _) (hσ01 _).1 (hσ01 _).2
        have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
        obtain ⟨x, -, hx⟩ := intermediate_value_Icc
          (show w.arg - M ≤ w.arg + M by linarith)
          ((continuous_iff_continuousAt.2 fun x => (hψd t _ x).choose_spec.2.continuousAt :
            Continuous (ψ t ‖w‖))).continuousOn
          (show w.arg ∈ Icc (ψ t ‖w‖ (w.arg - M)) (ψ t ‖w‖ (w.arg + M)) from
            ⟨by linarith [abs_le.1 (hb (w.arg - M))], by linarith [abs_le.1 (hb (w.arg + M))]⟩)
        exact ⟨x, hx⟩
      exact ⟨(‖w‖ : ℂ) * Complex.exp (x * Complex.I),
        by rw [hpolar t _ _ hr, hx, Complex.norm_mul_exp_arg_mul_I]⟩
  have hinj : ∀ t z, Injective (fderiv ℝ (f t) z) := fun t z => by
    have hft : ContDiff ℝ ∞ (f t) := hf.comp (contDiff_const.prodMk contDiff_id)
    rcases eq_or_ne z 0 with rfl | hz
    · have hev : f t =ᶠ[𝓝 0] id := by
        filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
        rw [mem_ball_zero_iff] at hy
        simp [f, F, hσ0 (‖y‖ ^ 2) (by nlinarith [norm_nonneg y])]
      rw [hev.fderiv_eq, fderiv_id]
      exact fun _ _ e => e
    set r := ‖z‖
    set x := z.arg
    have hr : 0 < r := norm_pos_iff.2 hz
    have hzx : (r : ℂ) * Complex.exp (x * Complex.I) = z := Complex.norm_mul_exp_arg_mul_I z
    obtain ⟨d, hd0, hψx⟩ := hψd t r x
    have hDf := (hft.differentiable (by simp) z).hasFDerivAt
    set E := Complex.exp ((ψ t r x : ℝ) * Complex.I)
    -- along the circle
    have hang : fderiv ℝ (f t) z (z * Complex.I) = (r : ℂ) * E * ((d : ℂ) * Complex.I) := by
      have h1 : HasDerivAt (fun y : ℝ => (r : ℂ) * Complex.exp (y * Complex.I))
          ((r : ℂ) * Complex.exp (x * Complex.I) * Complex.I) x := by
        simpa [mul_assoc] using
          ((((hasDerivAt_id x).ofReal_comp).mul_const Complex.I).cexp).const_mul (r : ℂ)
      have h2 : HasDerivAt (fun y : ℝ => f t ((r : ℂ) * Complex.exp (y * Complex.I)))
          ((r : ℂ) * (E * ((d : ℂ) * Complex.I))) x := by
        simp only [hpolar t r _ hr]
        exact (((hψx.ofReal_comp).mul_const Complex.I).cexp).const_mul (r : ℂ)
      rw [hzx] at h1
      rw [mul_assoc]
      exact (hDf.comp_hasDerivAt_of_eq x h1 hzx.symm).unique h2
    -- along the ray
    obtain ⟨a, hray⟩ : ∃ a : ℝ, fderiv ℝ (f t) z z = (r : ℂ) * E * (1 + (a : ℂ) * Complex.I) := by
      have hψs : HasDerivAt (fun s : ℝ => ψ t (s * r) x)
          (deriv (fun s : ℝ => ψ t (s * r) x) 1) 1 := DifferentiableAt.hasDerivAt <| by
        exact ((contDiff_const.add ((contDiff_const.mul
          (hσ.comp ((contDiff_id.mul contDiff_const).pow 2))).mul contDiff_const)).differentiable
          (by simp : (∞ : ℕ∞ω) ≠ 0) 1)
      set a := deriv (fun s : ℝ => ψ t (s * r) x) 1
      refine ⟨a, ?_⟩
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).ofReal_comp).mul_const z
      have h2 : HasDerivAt (fun s : ℝ => f t ((s : ℂ) * z))
          ((r : ℂ) * E + (r : ℂ) * (E * ((a : ℂ) * Complex.I))) 1 := by
        have e : (fun s : ℝ => f t ((s : ℂ) * z)) =ᶠ[𝓝 1]
            fun s => ((s : ℂ) * (r : ℂ)) * Complex.exp ((ψ t (s * r) x : ℝ) * Complex.I) := by
          filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs
          rw [← hzx, ← mul_assoc, ← Complex.ofReal_mul, hpolar t _ _ (mul_pos hs hr)]
        refine HasDerivAt.congr_of_eventuallyEq ?_ e
        refine (((((hasDerivAt_id (1 : ℝ)).ofReal_comp).mul_const (r : ℂ)).fun_mul
          ((hψs.ofReal_comp.mul_const Complex.I).cexp))).congr_deriv ?_
        simp [E]
      rw [(hDf.comp_hasDerivAt_of_eq 1 h1 (by simp)).unique h2]
      ring
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : v = (v / z).re • z + (v / z).im • (z * Complex.I) := by
      rw [Complex.real_smul, Complex.real_smul]
      conv_lhs => rw [← div_mul_cancel₀ v hz, ← Complex.re_add_im (v / z)]
      ring
    rw [hv', map_add, map_smul, map_smul, hang, hray, Complex.real_smul, Complex.real_smul] at hv
    have hv2 : ((v / z).re : ℂ) * (1 + (a : ℂ) * Complex.I) +
        ((v / z).im : ℂ) * ((d : ℂ) * Complex.I) = 0 := by
      have hne : (r : ℂ) * E ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
      refine (mul_eq_zero.1 (?_ : (r : ℂ) * E * _ = 0)).resolve_left hne
      rw [← hv]
      ring
    have hre := congrArg Complex.re hv2
    have him := congrArg Complex.im hv2
    simp at hre him
    rw [hv', hre]
    rw [hre] at him
    simp at him
    rw [him.resolve_right hd0.ne']
    simp
  obtain ⟨T, hT, hTi, hTf⟩ := exists_plane_path hf hbij hinj
  refine ⟨T, hT, hTi, fun z => ?_, fun t z => by rw [hTf, hnorm], fun t z hz => ?_, fun x => ?_⟩
  · simp [hTf, f, F]
  · simp [hTf, f, F, hσR (‖z‖ ^ 2) (pow_le_pow_left₀ (by linarith) hz 2)]
  · rw [hTf, show Complex.exp (x * Complex.I) = ((1 : ℝ) : ℂ) * Complex.exp (x * Complex.I) by simp,
      hpolar 1 1 x one_pos]
    simp [ψ, hσ1]

/-- At a point of the fixed circle a map which keeps the disc fixes the tangent and moves the
normal outwards; so the segment from its derivative to the identity is invertible. -/
theorem injective_segment_of_fix_circle (f : ℂ ≃ₘ[ℝ] ℂ)
    (hfix : ∀ x ∈ sphere (0 : ℂ) 1, f x = x) (hin : ∀ x : ℂ, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) {x : ℂ}
    (hx : x ∈ sphere (0 : ℂ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Injective ((1 - s) • fderiv ℝ f x + s • ContinuousLinearMap.id ℝ ℂ) := by
  rw [mem_sphere_zero_iff_norm] at hx
  have hd := (f.contDiff.differentiable (by simp) x).hasFDerivAt
  set D := fderiv ℝ f x
  have hx0 : x ≠ 0 := fun e => by simp [e] at hx
  have htan : D (x * Complex.I) = x * Complex.I := by
    have h1 : HasDerivAt (fun y : ℝ => x * Complex.exp (y * Complex.I)) (x * Complex.I) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp).const_mul x
    refine (hd.comp_hasDerivAt_of_eq 0 h1 (by simp)).unique
      (h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_))
    exact hfix _ (mem_sphere_zero_iff_norm.2 (by simp [hx, Complex.norm_exp_ofReal_mul_I]))
  have hnorm : 0 ≤ inner ℝ x (D x) := by
    have h1 : HasDerivAt (fun r : ℝ => f ((r : ℂ) * x)) (D x) 1 :=
      hd.comp_hasDerivAt_of_eq 1
        (by simpa using ((hasDerivAt_id (1 : ℝ)).ofReal_comp).mul_const x) (by simp)
    have h2 := h1.norm_sq
    have e1 : f (((1 : ℝ) : ℂ) * x) = x := by
      rw [Complex.ofReal_one, one_mul, hfix x (mem_sphere_zero_iff_norm.2 hx)]
    rw [e1] at h2
    have h3 := (hasDerivAt_iff_tendsto_slope.1 h2).mono_left
      (nhdsWithin_mono _ (show Iio (1 : ℝ) ⊆ {(1 : ℝ)}ᶜ from fun t ht => ne_of_lt ht))
    have h4 : 0 ≤ 2 * inner ℝ x (D x) := by
      refine ge_of_tendsto h3 ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
      have hle : ‖f ((t : ℂ) * x)‖ ≤ 1 := hin _ (by
        rw [norm_mul, Complex.norm_real, hx, mul_one, Real.norm_of_nonneg ht.1.le]
        exact ht.2.le)
      rw [slope_def_field, e1, hx, one_pow]
      exact div_nonneg_of_nonpos (by nlinarith [norm_nonneg (f ((t : ℂ) * x))])
        (by linarith [ht.2])
    linarith
  have hinjD : Injective D := by
    rw [show D = fderiv ℝ f x from rfl, ← mfderiv_eq_fderiv]
    exact (f.mfderivToContinuousLinearEquiv (by simp) x).injective
  set α := fun v : ℂ => (v / x).re
  set β := fun v : ℂ => (v / x).im
  have hsplit : ∀ v, v = α v • x + β v • (x * Complex.I) := fun v => by
    rw [Complex.real_smul, Complex.real_smul]
    conv_lhs => rw [← div_mul_cancel₀ v hx0, ← Complex.re_add_im (v / x)]
    ring
  have hxx : inner ℝ x x = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hxI : inner ℝ x (x * Complex.I) = (0 : ℝ) := by
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im]
    ring
  have hinner : ∀ v, inner ℝ x v = α v := fun v => by
    conv_lhs => rw [hsplit v]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hxx, hxI]
    ring
  have hpos : 0 < inner ℝ x (D x) := by
    refine hnorm.lt_of_ne fun e => ?_
    rw [hinner] at e
    have h9 : D x = D (β (D x) • (x * Complex.I)) := by
      rw [map_smul, htan]
      conv_lhs => rw [hsplit (D x), ← e, zero_smul, zero_add]
    have h10 := congrArg (fun y => inner ℝ x y) (hinjD h9)
    simp only [real_inner_smul_right, hxx, hxI, mul_zero] at h10
    exact one_ne_zero h10
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  change (1 - s) • D v + s • v = 0 at hv
  rw [hsplit v, map_add, map_smul, map_smul, htan] at hv
  have h5 := congrArg (fun y => inner ℝ x y) hv
  simp only [inner_add_right, real_inner_smul_right, hxx, hxI, inner_zero_right] at h5
  have hsp : 0 < (1 - s) * inner ℝ x (D x) + s := by
    rcases hs.2.eq_or_lt with h | h
    · simp [h]
    · linarith [mul_pos (sub_pos.2 h) hpos, hs.1]
  have hα : α v = 0 := (mul_eq_zero.1
    (show α v * ((1 - s) * inner ℝ x (D x) + s) = 0 by linarith)).resolve_right hsp.ne'
  rw [hα, zero_smul, zero_add, zero_smul, zero_add, ← add_smul, sub_add_cancel, one_smul] at hv
  rw [hsplit v, hα, hv, zero_smul, zero_add]

/-- **Maps of the disc.** An orientation-preserving map which keeps the disc is near the disc the
end of an isotopy which keeps the circle and rests outside a larger disc. -/
theorem exists_circle_motion (θ : ℂ ≃ₘ[ℝ] ℂ)
    (hpos : ∀ x, 0 < LinearMap.det ((fderiv ℝ θ x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ))
    (hD : θ '' closedBall (0 : ℂ) 1 = closedBall 0 1) {R : ℝ} (hR : 1 < R) :
    ∃ Θ : ℝ → ℂ ≃ₘ[ℝ] ℂ, ContDiff ℝ ∞ (fun q : ℝ × ℂ => Θ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℂ => (Θ q.1).symm q.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ t x, ‖Θ t x‖ = 1 ↔ ‖x‖ = 1) ∧ (∀ t (x : ℂ), R ≤ ‖x‖ → Θ t x = x) ∧
      ∀ᶠ x in 𝓝ˢ (closedBall (0 : ℂ) 1), Θ 1 x = θ x := by
  obtain ⟨h, hh, hp, hd, hθh⟩ := exists_circle_lift θ hpos hD
  obtain ⟨T, hT, hTi, hT0, hTn, hTR, hT1⟩ := exists_twist_path hh hp hd hR
  set f : ℂ ≃ₘ[ℝ] ℂ := θ.trans (T 1).symm
  have hfn : ∀ x, ‖f x‖ = ‖θ x‖ := fun x => by
    conv_rhs => rw [← (T 1).apply_symm_apply (θ x), hTn]
    rfl
  have hffix : ∀ x ∈ sphere (0 : ℂ) 1, f x = x := fun x hx => by
    have e : x = Complex.exp (x.arg * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I x, mem_sphere_zero_iff_norm.1 hx,
        Complex.ofReal_one, one_mul]
    show (T 1).symm (θ x) = x
    rw [e, hθh, ← hT1, (T 1).symm_apply_apply]
  have hfle : ∀ x, ‖f x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := fun x => by
    rw [hfn, ← mem_closedBall_zero_iff, ← mem_closedBall_zero_iff (a := x)]
    conv_lhs => rw [← hD]
    exact (EquivLike.injective θ).mem_set_image
  have hsum := fun x hx s hs => injective_segment_of_fix_circle f hffix (fun y => (hfle y).2)
    (x := x) hx (s := s) hs
  obtain ⟨Φ, hΦm, hΦim, hΦ0, ⟨C, hC, hCW, hΦC⟩, hΦK, hev⟩ :=
    exists_straighten_near f.contDiff (isCompact_sphere (0 : ℂ) 1) hffix hsum
      (W := ball 0 R) isOpen_ball fun x hx => by
        rw [mem_sphere_zero_iff_norm] at hx
        simp [hx, hR]
  have hΦ : ContDiff ℝ ∞ fun q : ℝ × ℂ => Φ q.1 q.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hΦm
    exact hΦm.contDiff
  have hΦi : ContDiff ℝ ∞ fun q : ℝ × ℂ => (Φ q.1).symm q.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hΦim
    exact hΦim.contDiff
  have hΦsph : ∀ t x, ‖Φ t x‖ = 1 ↔ ‖x‖ = 1 := fun t x => by
    refine ⟨fun e => ?_, fun e => by rw [hΦK t x (mem_sphere_zero_iff_norm.2 e), e]⟩
    have := hΦK t _ (mem_sphere_zero_iff_norm.2 e)
    rwa [(Φ t).injective this] at e
  have hΦle : ∀ t x, ‖x‖ ≤ 1 → ‖Φ t x‖ ≤ 1 := fun t x hx => by
    by_contra hgt
    obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value (mem_univ (0 : ℝ)) (mem_univ t)
      (f := fun s => ‖Φ s x‖) ((hΦ.continuous.comp
        (continuous_id.prodMk continuous_const)).norm).continuousOn
      (show (1 : ℝ) ∈ Icc ‖Φ 0 x‖ ‖Φ t x‖ from ⟨by rwa [hΦ0], (not_le.1 hgt).le⟩)
    have hx1 := (hΦsph u x).1 hu
    exact hgt (by rw [hΦK t x (mem_sphere_zero_iff_norm.2 hx1)]; exact hx)
  have hΦle' : ∀ t x, ‖x‖ ≤ 1 → ‖(Φ t).symm x‖ ≤ 1 := fun t x hx => by
    by_contra hgt
    have h0 : (Φ 0).symm x = x :=
      (Φ 0).injective (((Φ 0).apply_symm_apply x).trans (hΦ0 x).symm)
    obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value (mem_univ (0 : ℝ)) (mem_univ t)
      (f := fun s => ‖(Φ s).symm x‖) ((hΦi.continuous.comp
        (continuous_id.prodMk continuous_const)).norm).continuousOn
      (show (1 : ℝ) ∈ Icc ‖(Φ 0).symm x‖ ‖(Φ t).symm x‖ from ⟨by rwa [h0], (not_le.1 hgt).le⟩)
    have hx1 : ‖x‖ = 1 := by
      rw [← (Φ u).apply_symm_apply x]
      exact (hΦsph u _).2 hu
    have hfix := hΦK t x (mem_sphere_zero_iff_norm.2 hx1)
    exact hgt (by rw [← hfix, (Φ t).symm_apply_apply]; exact hx)
  -- what is left happens inside
  set g₀ : ℂ ≃ₘ[ℝ] ℂ := f.trans (Φ 1)
  obtain ⟨U, hU, hKU, hUf⟩ := eventually_nhdsSet_iff_exists.1 hev
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_sphere (0 : ℂ) 1).exists_cthickening_subset_open hU hKU
  have hnear : ∀ x : ℂ, |‖x‖ - 1| ≤ δ → x ≠ 0 → g₀ x = x := fun x hx hx0 => by
    refine hUf x (hδU (mem_cthickening_of_dist_le x (((‖x‖⁻¹ : ℝ) : ℂ) * x) δ _ ?_ ?_))
    · rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
    · rw [dist_eq_norm, show x - ((‖x‖⁻¹ : ℝ) : ℂ) * x = (((1 - ‖x‖⁻¹) : ℝ) : ℂ) * x by
        push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |1 - ‖x‖⁻¹| * ‖x‖ = |(1 - ‖x‖⁻¹) * ‖x‖| := by rw [abs_mul, abs_norm]
        _ = |‖x‖ - 1| := by rw [sub_mul, one_mul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
        _ ≤ δ := hx
  set ε := min δ (1 / 2)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  have hg₀le : ∀ x, ‖g₀ x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := fun x => by
    refine Iff.trans ⟨fun e => ?_, hΦle 1 _⟩ (hfle x)
    have := hΦle' 1 _ e
    rwa [show (Φ 1).symm (g₀ x) = f x from (Φ 1).symm_apply_apply _] at this
  let g : ℂ → ℂ := fun x => if ‖x‖ ≤ 1 then g₀ x else x
  let gi : ℂ → ℂ := fun x => if ‖x‖ ≤ 1 then g₀.symm x else x
  have hginv : LeftInverse gi g := fun x => by
    by_cases hx : ‖x‖ ≤ 1
    · simp only [g, gi, if_pos hx, if_pos ((hg₀le x).2 hx), g₀.symm_apply_apply]
    · simp only [g, gi, if_neg hx]
  have hbd : ∀ x : ℂ, 1 - ε ≤ ‖x‖ → g x = x ∧ gi x = x := fun x hx => by
    by_cases h1 : ‖x‖ ≤ 1
    · have e := hnear x (abs_le.2 ⟨by linarith [min_le_left δ (1 / 2)], by linarith⟩) fun h0 => by
        rw [h0, norm_zero] at hx
        linarith [min_le_right δ (1 / 2)]
      refine ⟨by simp only [g, if_pos h1, e], ?_⟩
      simp only [gi, if_pos h1]
      conv_lhs => rw [← e]
      exact g₀.symm_apply_apply x
    · simp only [g, gi, if_neg h1, and_self]
  have hsm : ∀ (q₀ : ℂ ≃ₘ[ℝ] ℂ) (q : ℂ → ℂ), (∀ x : ℂ, ‖x‖ ≤ 1 → q x = q₀ x) →
      (∀ x : ℂ, 1 - ε ≤ ‖x‖ → q x = x) → ContDiff ℝ ∞ q := fun q₀ q h1 h2 =>
    contDiff_iff_contDiffAt.2 fun x => by
      rcases lt_or_ge ‖x‖ 1 with hx | hx
      · exact q₀.contDiff.contDiffAt.congr_of_eventuallyEq
          ((continuous_norm.continuousAt.eventually_lt continuousAt_const hx).mono
            fun y hy => h1 y hy.le)
      · refine contDiffAt_id.congr_of_eventuallyEq ?_
        exact (continuousAt_const.eventually_lt continuous_norm.continuousAt
          (show 1 - ε < ‖x‖ by linarith)).mono fun y hy => h2 y hy.le
  obtain ⟨H, Hi, hH, hHi, hHl, hHr, hH0, hH1, hHR⟩ := exists_isotopy_in_disc (f := g) (fi := gi)
    (hsm g₀ g (fun x hx => if_pos hx) fun x hx => (hbd x hx).1)
    (hsm g₀.symm gi (fun x hx => if_pos hx) fun x hx => (hbd x hx).2) hginv
    (R := 1 - ε) (by linarith [min_le_right δ (1 / 2)]) fun x hx => (hbd x hx).1
  let H' : ℝ → ℂ ≃ₘ[ℝ] ℂ := fun t =>
    { toEquiv := ⟨H t, Hi t, hHl t, hHr t⟩
      contMDiff_toFun := (hH.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hHi.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  refine ⟨fun t => ((H' t).trans (Φ t).symm).trans (T t), ?_, ?_, fun x => ?_, fun t x => ?_,
    fun t x hx => ?_, ?_⟩
  · exact hT.comp (contDiff_fst.prodMk (hΦi.comp (contDiff_fst.prodMk hH)))
  · exact hHi.comp (contDiff_fst.prodMk (hΦ.comp (contDiff_fst.prodMk hTi)))
  · show T 0 ((Φ 0).symm (H 0 x)) = x
    rw [hH0, hT0]
    exact (Φ 0).injective (((Φ 0).apply_symm_apply x).trans (hΦ0 x).symm)
  · show ‖T t ((Φ t).symm (H t x))‖ = 1 ↔ ‖x‖ = 1
    rw [hTn, ← hΦsph t ((Φ t).symm (H t x)), (Φ t).apply_symm_apply]
    refine ⟨fun e => ?_, fun e => by rw [hHR t x (by linarith), e]⟩
    have hle : 1 - ε ≤ ‖H t x‖ := by linarith
    have hx : H t x = x := (H' t).injective (hHR t _ hle)
    rwa [hx] at e
  · show T t ((Φ t).symm (H t x)) = x
    rw [hHR t x (by linarith)]
    have e : Φ t x = x := hΦC t x fun hxC => by
      have := hCW hxC
      rw [mem_ball_zero_iff] at this
      linarith
    conv_lhs => rw [← e, (Φ t).symm_apply_apply, hTR t x hx]
  · have hev2 : ∀ᶠ x in 𝓝ˢ (closedBall (0 : ℂ) 1), ‖x‖ < 1 + ε :=
      (isOpen_lt continuous_norm continuous_const).mem_nhdsSet.2 fun x hx => by
        show ‖x‖ < 1 + ε
        linarith [mem_closedBall_zero_iff.1 hx]
    filter_upwards [hev2] with x hx
    show T 1 ((Φ 1).symm (H 1 x)) = θ x
    have e : g x = g₀ x := by
      by_cases h1 : ‖x‖ ≤ 1
      · exact if_pos h1
      · rw [show g x = x from if_neg h1, hnear x (abs_le.2 ⟨by linarith,
          by linarith [min_le_left δ (1 / 2)]⟩) fun h0 => h1 (by simp [h0])]
    rw [hH1, e]
    show T 1 ((Φ 1).symm (Φ 1 ((T 1).symm (θ x)))) = θ x
    rw [(Φ 1).symm_apply_apply, (T 1).apply_symm_apply]

end HandleCalculus.Gamma4

end
