/-
Holomorphic curves in small coordinates, near punctures.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.VectorField
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.CurveBoxes
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.CylinderEstimates
import Canon.Lemmas.FloerApplications.Taubes.Surface.Height
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.ChartDerivative

/-!
# Holomorphic curves in small coordinates near punctures

Near a puncture a holomorphic curve is almost a cylinder over a closed orbit.  In the logarithm of a
chart its derivative is bounded above and below, and translations of the curve are nearly
translations of the coordinate.

## Main definitions

* `FarFloer.Taubes.HasShift ι v K W κ`: in the coordinate `κ` the translates of the curve are nearly
  the curve, up to errors of the size `W`.

## Main results

* `FarFloer.Taubes.exists_isCurveBox_end`: small coordinates near a puncture.
-/

universe u

open Complex EmbeddedContact EmbeddedContact.Ends Filter HeegaardFloer Manifold Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {N : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : M → EuclideanSpace ℝ (Fin N)}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M}

variable (ι v) in
/-- The curve, translated by a small number, is nearly the curve at another point of the box. -/
def HasShift (K W : ℝ) (κ : ℂ → v.Domain) : Prop :=
  ∀ c : ℝ, K * |c| < 1 → ∃ ξ : ℂ, ‖ξ‖ ≤ K * |c| ∧
    ‖ambientCurve ι v (κ ξ) + (c, 0) - ambientCurve ι v (κ 0)‖ ≤ K * W * |c| ∧
    ‖fderiv ℝ (fun ξ => ambientCurve ι v (κ ξ)) ξ -
      fderiv ℝ (fun ξ => ambientCurve ι v (κ ξ)) 0‖ ≤ K * W * |c|

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
theorem HasShift.mono {K K' W W' : ℝ} {κ : ℂ → v.Domain} (h : HasShift ι v K W κ) (hK : K ≤ K')
    (hK0 : 0 ≤ K) (hW : W ≤ W') (hW0 : 0 ≤ W) : HasShift ι v K' W' κ := by
  intro c hc
  have h1 := mul_le_mul_of_nonneg_right hK (abs_nonneg c)
  obtain ⟨ξ, h2, h3, h4⟩ := h c (h1.trans_lt hc)
  have h5 : K * W * |c| ≤ K' * W' * |c| := by gcongr; exact hK0.trans hK
  exact ⟨ξ, h2.trans h1, h3.trans h5, h4.trans h5⟩

/-- The derivative of a logarithmic coordinate is complex linear. -/
theorem exists_hasMFDerivAt_symm {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [IsManifold 𝓘(ℂ) ω D] {p : D} {y x : ℂ} (h : y + x * exp 0 ∈ (chartAt ℂ p).target) :
    ∃ L : ℂ →L[ℂ] ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (fun ξ => (chartAt ℂ p).symm (y + x * exp ξ)) 0 (L.restrictScalars ℝ) := by
  have : IsManifold 𝓘(ℂ) 1 D := .of_le (n := ω) (by simp)
  have h1 := ((mdifferentiable_chart (I := 𝓘(ℂ)) p).symm.mdifferentiableAt h).hasMFDerivAt.comp 0
    ((((hasDerivAt_exp 0).const_mul x).const_add y).hasFDerivAt.hasMFDerivAt)
  exact ⟨_, FurtherProofs.ContactClass.Stein.hasMFDerivAt_restrictScalars h1⟩

/-- **Boxes near a puncture**, in which the curve nearly commutes with the translations. -/
theorem exists_isCurveBox_end [CompactSpace M] [T2Space M]
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι) (hι1 : Function.Injective ι)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x)) (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hv : v.IsCurve α J.1) {p : v.Domain} (hp : p ∈ v.punctures) :
    ∃ K δ : ℝ, 0 < δ ∧ ∀ᶠ z in 𝓝[≠] p, ∀ κ : ℂ → v.Domain, (κ = fun ξ => (chartAt ℂ p).symm
      (chartAt ℂ p p + (chartAt ℂ p z - chartAt ℂ p p) * exp ξ)) →
        IsCurveBox ι v K 1 κ ∧ HasShift ι v K (heightWeight v δ z) κ := by
  obtain ⟨-, hT2, -, hman, hvs, hvJ, hends, -⟩ := hv
  obtain ⟨σ, O, m, hend⟩ := hends p hp
  obtain ⟨Ψ, w, T, t₀, c₀, s₀, δ, hT, hδ, hΨ, -, hw, hvw⟩ :=
    exists_endCylinder hα hn J.2 hvs hvJ hend
  obtain ⟨C, hC, hCl⟩ := exists_metricLength_le hα J.2 hι hι1 hι2
  let Q (q : ℝ × ℝ) : ℝ × EuclideanSpace ℝ (Fin N) :=
    ambientCurve ι v (v.endPoint p 1 (Real.exp (-(2 * Real.pi * q.1)), q.2 + t₀))
  have hQ (q : ℝ × ℝ) (hq : s₀ < q.1) : Q q = (((σ : ℤ) * T : ℝ) * (q.1 + c₀ + (w q).1),
      (fun x => ι (Ψ x)) ((q.2, 0) + (w q).2)) := by
    simp only [Q, ambientCurve, hvw q hq]
    rw [mul_assoc]
  obtain ⟨K, s₁, hK, hs₁, h⟩ := exists_cylinder_estimates (hι.comp hΨ).contDiff hδ hw hQ (|t₀| + 1)
  have hσ : |((σ : ℤ) * T : ℝ)| = T := by
    rcases Int.units_eq_one_or σ with h | h <;> simp [h, abs_of_pos hT]
  obtain ⟨s₂, hs₂⟩ := eventually_comap_fst.1 ((hw.tendsto hδ).eventually
    (closedBall_mem_nhds 0 one_pos))
  set φ := chartAt ℂ p with hφ
  have hφp : ContinuousAt φ p := φ.continuousAt (mem_chart_source ℂ p)
  set T' : ℝ := (σ : ℤ) * T
  set E := Real.exp (δ * (|c₀| + 1))
  set s := max (max s₀ s₁) s₂ with hs
  have hπ := Real.pi_pos
  have hKT : 0 ≤ K / T * E := by positivity
  have hCT : 0 ≤ 4 * Real.pi * C ^ 2 / T := by positivity
  have hπT : 0 ≤ 2 * Real.pi / T := by positivity
  refine ⟨K + (4 * Real.pi * C ^ 2 / T + 2 * Real.pi / T + K / T * E), δ / T, by positivity, ?_⟩
  have h1 : ∀ᶠ z in 𝓝 p, φ z ∈ ball (φ p) (Real.exp (-(2 * Real.pi * (s + 1)))) :=
    hφp.eventually (isOpen_ball.eventually_mem (mem_ball_self (Real.exp_pos _)))
  have h2 : ∀ᶠ z in 𝓝[≠] p, φ z ≠ φ p := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds
      (mem_chart_source ℂ p))] with z hz hzs h
    exact hz (φ.injOn hzs (mem_chart_source ℂ p) h)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, h2, mem_nhdsWithin_of_mem_nhds
    (φ.open_source.mem_nhds (mem_chart_source ℂ p)), eventually_mem_interior p] with z h1 h2 hzs hzi
    κ hκ
  set x := φ z - φ p
  have hx0 : x ≠ 0 := sub_ne_zero.2 h2
  -- the coordinate of the end
  set ζ := -log x / (2 * Real.pi) with hζ
  have hζx : exp (-(2 * Real.pi * ζ)) = x := by
    rw [hζ, mul_div_cancel₀ _ (by simp [hπ.ne']), neg_neg, exp_log hx0]
  have hζs : s + 1 < ζ.re := by
    have h3 : ‖x‖ = Real.exp (-(2 * Real.pi * ζ.re)) := by
      rw [← hζx, norm_exp]
      congr 1
      simp
    rw [mem_ball_iff_norm, h3, Real.exp_lt_exp] at h1
    nlinarith
  have hζi : |ζ.im| ≤ 1 / 2 := by
    have h3 : ζ.im = -arg x / (2 * Real.pi) := by
      have h4 : ζ = ((2 * Real.pi)⁻¹ : ℝ) * -log x := by
        rw [hζ]
        push_cast
        field_simp
      rw [h4, im_ofReal_mul, neg_im, log_im]
      field_simp
    rw [h3, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      div_le_iff₀ (by positivity)]
    linarith [abs_arg_le_pi x]
  set q₀ : ℝ × ℝ := (ζ.re, ζ.im - t₀)
  let b : ℂ →L[ℝ] ℝ × ℝ := (-(2 * Real.pi)⁻¹) • reCLM.prod imCLM
  have hκQ (ξ : ℂ) : ambientCurve ι v (κ ξ) = Q (q₀ + b ξ) := by
    have h3 := endMap_eq v p 1 (ζ - ξ / (2 * Real.pi))
    have h4 : exp (-(2 * Real.pi * ((1 : ℤˣ) : ℤ) * (ζ - ξ / (2 * Real.pi)))) = x * exp ξ := by
      rw [← hζx, ← exp_add]
      congr 1
      have : (Real.pi : ℂ) ≠ 0 := by simp [hπ.ne']
      push_cast
      field_simp
      ring
    rw [h4] at h3
    rw [hκ]
    change ambientCurve ι v (φ.symm (φ p + x * exp ξ)) = _
    rw [← h3]
    have h5 : ξ / (2 * Real.pi) = ((2 * Real.pi)⁻¹ : ℝ) * ξ := by
      push_cast
      field_simp
    refine congrArg (fun q : ℝ × ℝ => ambientCurve ι v (v.endPoint p 1 q)) (Prod.ext ?_ ?_)
    · simp [q₀, b, h5]
      ring
    · simp [q₀, b, h5]
      ring
  have hb (ξ : ℂ) : ‖b ξ‖ ≤ (2 * Real.pi)⁻¹ * ‖ξ‖ := by
    have h3 : b ξ = (-(2 * Real.pi)⁻¹) • ((ξ.re, ξ.im) : ℝ × ℝ) := rfl
    rw [h3, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact max_le (abs_re_le_norm ξ) (abs_im_le_norm ξ)
  have hπ2 : (2 * Real.pi)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos (by linarith [Real.two_le_pi])
  have hq {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) : s < (q₀ + b ξ).1 ∧ |(q₀ + b ξ).2| ≤ |t₀| + 1 := by
    have h3 : ‖b ξ‖ ≤ 1 / 2 := (hb ξ).trans (by nlinarith [norm_nonneg ξ])
    have h4 := (norm_fst_le _).trans h3
    have h5 := (norm_snd_le _).trans h3
    rw [Real.norm_eq_abs] at h4 h5
    refine ⟨?_, ?_⟩
    · have := (abs_le.1 h4).1
      change s < ζ.re + (b ξ).1
      linarith
    · change |ζ.im - t₀ + (b ξ).2| ≤ _
      linarith [abs_add_le (ζ.im - t₀) (b ξ).2, abs_sub ζ.im t₀]
  have hs₁s : s₁ ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  have hF {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) : HasFDerivAt (fun ξ => ambientCurve ι v (κ ξ))
      ((fderiv ℝ Q (q₀ + b ξ)).comp b) ξ := by
    simp only [hκQ]
    exact (h _ (hs₁s.trans_lt (hq hξ).1) (hq hξ).2).1.hasFDerivAt.comp ξ
      (b.hasFDerivAt.const_add q₀)
  have h0 : ‖(0 : ℂ)‖ ≤ 1 := by simp
  have hb1 : ‖b‖ ≤ 1 := b.opNorm_le_bound zero_le_one fun ξ => (hb ξ).trans (by
    gcongr
    linarith)
  have hκ0 : κ 0 = z := by
    rw [hκ]
    simp [x, φ.left_inv hzs]
  constructor
  · refine ⟨one_pos, le_rfl, fun hξ => (hF hξ.le).differentiableAt, ?_, fun a => ?_,
      fun {ξ ξ'} hξ hξ' => ?_⟩
    · rw [(hF h0).fderiv]
      calc _ ≤ K * 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
            (h _ (hs₁s.trans_lt (hq h0).1) (hq h0).2).2.1 hb1 (norm_nonneg _) hK)
        _ ≤ _ := by gcongr; linarith
    · -- the curve is conformal
      obtain ⟨L, hL⟩ := exists_hasMFDerivAt_symm (p := p) (y := φ p) (x := x)
        (by simpa [x] using φ.map_source hzs)
      have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ 0 (L.restrictScalars ℝ) := by rwa [hκ]
      have h4 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) v.map (κ 0) := by
        rw [hκ0]
        exact (hvs.contMDiffAt (isOpen_punctured.mem_nhds hzi)).mdifferentiableAt (by simp)
      have h5 : HasFDerivAt (fun ξ => ambientCurve ι v (κ ξ))
          ((ambientVector ι (v.map (κ 0)).2).comp
            ((curveDeriv v (κ 0)).comp (L.restrictScalars ℝ))) 0 :=
        ((hasMFDerivAt_ambientCurve hι h4).comp 0 h3).hasFDerivAt
      have h6 (a : ℂ) : ambientVector ι (v.map (κ 0)).2 (curveDeriv v (κ 0) (a * L 1)) =
          fderiv ℝ Q (q₀ + b 0) (b a) := by
        have h7 := DFunLike.congr_fun (h5.unique (hF h0)) a
        rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
        exact h7
      have h7 : metricLength α J.1 (v.map (κ 0)).2 (curveDeriv v (κ 0) (a * L 1)) =
          ‖a‖ * metricLength α J.1 (v.map (κ 0)).2 (curveDeriv v (κ 0) (1 * L 1)) := by
        rw [one_mul, ← complexLine_curveDeriv hα J.2 (hvJ _ (hκ0 ▸ hzi)),
          metricLength_complexLine hα J.2]
      have h8 := (hCl (v.map (κ 0)).2 (curveDeriv v (κ 0) (a * L 1))).1
      have h9 := (hCl (v.map (κ 0)).2 (curveDeriv v (κ 0) (1 * L 1))).2
      rw [h6] at h8 h9
      have h10 : T / (4 * Real.pi) ≤ ‖fderiv ℝ Q (q₀ + b 0) (b 1)‖ := by
        have h11 := (h _ (hs₁s.trans_lt (hq h0).1) (hq h0).2).2.2.1
        have h12 : b 1 = (-(2 * Real.pi)⁻¹) • ((1, 0) : ℝ × ℝ) := rfl
        rw [h12, map_smul, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
        rw [hσ] at h11
        have h13 := h11.trans ((Real.norm_eq_abs _).symm.trans_le (norm_fst_le _))
        calc T / (4 * Real.pi) = (2 * Real.pi)⁻¹ * (T / 2) := by field_simp; norm_num
          _ ≤ _ := by gcongr
      rw [(hF h0).fderiv, one_mul]
      have h11 : ‖a‖ * (T / (4 * Real.pi)) ≤ C ^ 2 * ‖fderiv ℝ Q (q₀ + b 0) (b a)‖ := by
        calc ‖a‖ * (T / (4 * Real.pi)) ≤ ‖a‖ * (C * metricLength α J.1 (v.map (κ 0)).2
              (curveDeriv v (κ 0) (1 * L 1))) := by gcongr; exact h10.trans h9
          _ = C * metricLength α J.1 (v.map (κ 0)).2 (curveDeriv v (κ 0) (a * L 1)) := by
            rw [h7]
            ring
          _ ≤ C * (C * ‖fderiv ℝ Q (q₀ + b 0) (b a)‖) := by gcongr
          _ = _ := by ring
      have h12 : ‖a‖ = 4 * Real.pi / T * (‖a‖ * (T / (4 * Real.pi))) := by field_simp
      rw [h12]
      calc _ ≤ 4 * Real.pi / T * (C ^ 2 * ‖fderiv ℝ Q (q₀ + b 0) (b a)‖) := by gcongr
        _ = 4 * Real.pi * C ^ 2 / T * ‖fderiv ℝ Q (q₀ + b 0) (b a)‖ := by ring
        _ ≤ _ := by
          change _ ≤ _ * ‖fderiv ℝ Q (q₀ + b 0) (b a)‖
          gcongr
          linarith
    · rw [(hF hξ.le).fderiv, (hF hξ'.le).fderiv, ← ContinuousLinearMap.sub_comp]
      have h3 := (h _ (hs₁s.trans_lt (hq hξ.le).1) (hq hξ.le).2).2.2.2.1 (q₀ + b ξ')
        (hs₁s.trans_lt (hq hξ'.le).1) (hq hξ'.le).2
      rw [add_sub_add_left_eq_sub, ← map_sub] at h3
      calc _ ≤ K * ‖b (ξ - ξ')‖ * 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul h3 hb1 (norm_nonneg _) (by positivity))
        _ ≤ K * (1 * ‖ξ - ξ'‖) * 1 := by gcongr; exact b.le_of_opNorm_le hb1 _
        _ = K * 1 * ‖ξ - ξ'‖ := by ring
        _ ≤ _ := by gcongr; linarith
  · intro c hc
    have hσ0 : T' ≠ 0 := by
      rw [← abs_pos, hσ]
      exact hT
    set ξ : ℂ := ((2 * Real.pi * c / T' : ℝ) : ℂ) with hξ
    have h3 : ‖ξ‖ = 2 * Real.pi / T * |c| := by
      rw [hξ, norm_real, Real.norm_eq_abs, abs_div, hσ, abs_mul, abs_of_pos (by positivity)]
      ring
    have h4 : b ξ = (-c / T', 0) := by
      have h5 : b ξ = (-(2 * Real.pi)⁻¹) • ((ξ.re, ξ.im) : ℝ × ℝ) := rfl
      rw [h5, hξ, ofReal_re, ofReal_im]
      refine Prod.ext ?_ ?_
      · simp
        field_simp
      · simp
    have h5 : ‖ξ‖ ≤ (K + (4 * Real.pi * C ^ 2 / T + 2 * Real.pi / T + K / T * E)) * |c| := by
      rw [h3]
      gcongr
      linarith
    have h6 : ‖ξ‖ ≤ 1 := h5.trans hc.le
    have h7 : |-c / T'| = |c| / T := by rw [abs_div, abs_neg, hσ]
    have h8 : |-c / T'| ≤ 1 := by
      rw [h7]
      refine le_trans ?_ h6
      rw [h3, div_mul_eq_mul_div]
      gcongr
      exact le_mul_of_one_le_left (abs_nonneg c) (by linarith [Real.two_le_pi])
    have h9 : q₀ + b 0 = q₀ := by rw [map_zero, add_zero]
    have h10 : q₀ + b ξ = (q₀.1 + -c / T', q₀.2) := by
      rw [h4]
      exact Prod.ext rfl (add_zero _)
    have hq0 := hq h0
    rw [h9] at hq0
    have hq1 := (hq h6).1
    rw [h10] at hq1
    obtain ⟨h11, h12⟩ := (h q₀ (hs₁s.trans_lt hq0.1) hq0.2).2.2.2.2 (-c / T') h8 (hs₁s.trans_lt hq1)
    have h13 : K * Real.exp (-δ * q₀.1) * |-c / T'| ≤
        (K + (4 * Real.pi * C ^ 2 / T + 2 * Real.pi / T + K / T * E)) *
          heightWeight v (δ / T) z * |c| := by
      have h14 : |(v.map z).1| ≤ T * (q₀.1 + (|c₀| + 1)) := by
        have h15 := congrArg Prod.fst ((hκQ 0).symm.trans (congrArg _ hκ0))
        rw [h9, hQ q₀ (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hq0.1)] at h15
        change T' * (q₀.1 + c₀ + (w q₀).1) = (v.map z).1 at h15
        rw [← h15, abs_mul, hσ]
        gcongr
        have h16 := (norm_fst_le (w q₀)).trans (mem_closedBall_zero_iff.1
          (hs₂ q₀ ((le_max_right _ _).trans_lt hq0.1)))
        rw [Real.norm_eq_abs] at h16
        have h17 : 0 ≤ q₀.1 := hs₁.trans (hs₁s.trans hq0.1.le)
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) h16).trans (le_of_eq ?_))
        rw [abs_of_nonneg h17]
        ring
      have h15 : Real.exp (-δ * q₀.1) ≤ E * heightWeight v (δ / T) z := by
        rw [heightWeight, ← Real.exp_add, Real.exp_le_exp]
        have h16 := mul_le_mul_of_nonneg_left h14 (by positivity : 0 ≤ δ / T)
        have h17 : δ / T * (T * (q₀.1 + (|c₀| + 1))) = δ * q₀.1 + δ * (|c₀| + 1) := by
          field_simp
        linarith
      have hW : 0 < heightWeight v (δ / T) z := Real.exp_pos _
      rw [h7]
      calc K * Real.exp (-δ * q₀.1) * (|c| / T) ≤ K * (E * heightWeight v (δ / T) z) *
            (|c| / T) := by gcongr
        _ = K / T * E * heightWeight v (δ / T) z * |c| := by ring
        _ ≤ _ := by gcongr; linarith
    rw [← h10] at h11 h12
    refine ⟨ξ, h5, ?_, ?_⟩
    · rw [hκQ, hκQ, h9, add_sub_right_comm]
      refine le_trans (le_of_eq (congrArg norm ?_)) (h11.trans h13)
      rw [sub_eq_add_neg _ (_, (0 : EuclideanSpace ℝ (Fin N)))]
      refine congrArg _ (Prod.ext ?_ (by simp))
      change c = -(T' * (-c / T'))
      field_simp
    · rw [(hF h6).fderiv, (hF h0).fderiv, ← ContinuousLinearMap.sub_comp, h9]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (le_trans ?_ (h12.trans h13))
      exact mul_le_of_le_one_right (norm_nonneg _) hb1

end FarFloer.Taubes
