/-
Waves along paths of reducible pairs.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LineLocalisation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.WaveTangent

/-!
# Waves along paths of reducible pairs

At a reducible pair the integrals of a phase atlas do not depend on the phase of the spinors, and a
wave is the cosine of one of them.  So a path of reducible pairs gives a curve in the dual of the
space of test functions, and integrals over the path can be localised along this curve.

## Main results

* `FurtherProofs.MonopoleKnot.PhaseAtlas.eq_zero_of_integral_mul_wave`: a function of the time is
  zero if its integrals against all waves along the path vanish.
* `FurtherProofs.MonopoleKnot.PhaseAtlas.exists_eq_timeDeriv_add_of_reducible`: a path of
  variations which is orthogonal to the products of a function with waves is tangent to the path
  modulo gauge.
-/

open scoped Manifold ContDiff Real Topology
open MeasureTheory Set Manifold MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot.PhaseAtlas

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (P : PhaseAtlas e) (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x} (V : DenseCurve Y P.Test)

/-- A wave at a reducible pair. -/
theorem wave_eq_of_snd_eq_zero (p : ℝ × ℝ) {x : MonopoleFloer.Field Y} (hx : x.2 = 0) :
    P.wave he u V p x = 2 * π * Real.cos (P.total he u (V.curve p.1) 1 x + p.2) := by
  have h (w : ℂ) : P.total he u (V.curve p.1) w x = P.total he u (V.curve p.1) 1 x := by
    simp [total, spinor, hx, SeibergWitten.spinorSMul]
  simp only [wave, h, setIntegral_const, smul_eq_mul]
  rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

variable [CompactSpace Y] [T2Space Y]
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
    ∀ x, u x ≠ 0) {p : ℕ → ℝ × ℝ}
  (hp : Icc 0 1 ×ˢ Icc (-π) π ⊆ closure (range p)) {x b : ℝ → MonopoleFloer.Field Y}
  (hx : IsSmoothFamily x) (hx0 : ∀ t, (x t).2 = 0)
include hu hx

/-- The derivatives of an integral along a path of variations. -/
private theorem integrable_mul_deriv {v : Y → P.Test} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v)
    (hb : IsSmoothFamily b) {κ : ℝ → ℝ} (hκ : Continuous κ)
    (hκi : Integrable fun t => κ t * fieldNorm e 0 (b t)) {R : ℝ}
    (hR : ∀ t, fieldNorm e 0 (x t) ≤ R) :
    Continuous (fun t => κ t * deriv (fun a : ℝ => P.total he u v 1 (x t + a • b t)) 0) ∧
      Integrable fun t => κ t * deriv (fun a : ℝ => P.total he u v 1 (x t + a • b t)) 0 := by
  obtain ⟨G, hG⟩ := P.exists_isPhaseFunction he hu (isSmoothFunctionFamily_const (P := ℝ) hv)
    (w := fun _ => 1) contDiff_const
  have h1 := hκ.mul (continuous_deriv_zero (f := fun t a => P.total he u v 1 (x t + a • b t))
    (hG.contDiff he (s := fun _ => 0) contDiff_const (isSmoothFamily_variation hx hb contDiff_id)))
  obtain ⟨C, hC⟩ := P.exists_abs_deriv_total_le he hu hx hb hv hR
  refine ⟨h1, (hκi.abs.const_mul C).mono' h1.aestronglyMeasurable (ae_of_all _ fun t => ?_)⟩
  have h2 : |fieldNorm e 0 (b t)| = fieldNorm e 0 (b t) := abs_of_nonneg (Real.sqrt_nonneg _)
  rw [norm_mul, abs_mul, h2, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hC 1 t (by simp)) (norm_nonneg _)

section Integrals

variable (hb : IsSmoothFamily b) {m κ : ℝ → ℝ} (hm : Continuous m) (hmi : Integrable m)
  (hκ : Continuous κ) (hκi : Integrable fun t => κ t * fieldNorm e 0 (b t))
include hx0 hb hm hmi hκ hκi

/-- The oscillatory integrals over a path of reducible pairs are continuous in the parameter. -/
private theorem continuous_integral :
    Continuous fun q : ℝ × ℝ => ∫ t, m t * Real.cos (P.total he u (V.curve q.1) 1 (x t) + q.2) -
      κ t * deriv (fun a : ℝ => P.total he u (V.curve q.1) 1 (x t + a • b t)) 0 *
        Real.sin (P.total he u (V.curve q.1) 1 (x t) + q.2) := by
  obtain ⟨G, hG⟩ := P.exists_isPhaseFunction he hu V.isSmoothFunctionFamily_curve
    (w := fun _ => 1) contDiff_const
  have h1 : Continuous fun q : (ℝ × ℝ) × ℝ => P.total he u (V.curve q.1.1) 1 (x q.2) + q.1.2 :=
    (hG.contDiff he (contDiff_fst.comp contDiff_fst) (isSmoothFamily_comp hx
      contDiff_snd)).continuous.add (continuous_snd.comp continuous_fst)
  have h2 : Continuous fun q : (ℝ × ℝ) × ℝ =>
      deriv (fun a : ℝ => P.total he u (V.curve q.1.1) 1 (x q.2 + a • b q.2)) 0 :=
    continuous_deriv_zero (f := fun (q : (ℝ × ℝ) × ℝ) a =>
      P.total he u (V.curve q.1.1) 1 (x q.2 + a • b q.2)) (hG.contDiff he (contDiff_fst.comp
        (contDiff_fst.comp contDiff_fst)) (isSmoothFamily_variation hx hb contDiff_snd))
  have h3 := ((hm.comp continuous_snd).mul (Real.continuous_cos.comp h1)).sub
    (((hκ.comp continuous_snd).mul h2).mul (Real.continuous_sin.comp h1))
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  obtain ⟨C, hC⟩ := hG.exists_abs_deriv_le he (isCompact_closedBall p₀.1 1)
  refine continuousAt_of_dominated (bound := fun t => |m t| + C * |κ t * fieldNorm e 0 (b t)|)
    (.of_forall fun p => (h3.comp (Continuous.prodMk_right p)).aestronglyMeasurable) ?_
      (hmi.abs.add (hκi.abs.const_mul _)) (ae_of_all _ fun t =>
        (h3.comp (Continuous.prodMk_left t)).continuousAt)
  filter_upwards [Metric.closedBall_mem_nhds p₀ one_pos] with p hp
  refine ae_of_all _ fun t => (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  · have h4 := hC p.1 (Metric.mem_closedBall.2 ((le_max_left _ _).trans hp)) _ _
      (isSmoothField_slice hx t) (isSmoothField_slice hb t)
    have h5 : |fieldNorm e 0 (b t)| = fieldNorm e 0 (b t) := abs_of_nonneg (Real.sqrt_nonneg _)
    rw [norm_mul, norm_mul]
    refine (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans ?_
    rw [abs_mul, h5, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa [hx0] using h4

variable (hb0 : ∀ t, (b t).2 = 0) (h : ∀ j, ∫ t, m t * P.wave he u V (p j) (x t) +
  κ t * deriv (fun a : ℝ => P.wave he u V (p j) (x t + a • b t)) 0 = 0)
include hp hb0 h

/-- The oscillatory integrals over a path of reducible pairs, if those for the waves vanish. -/
private theorem integral_eq_zero_of_wave {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (r : ℝ) :
    ∫ t, m t * Real.cos (P.total he u (V.curve s) 1 (x t) + r) -
      κ t * deriv (fun a : ℝ => P.total he u (V.curve s) 1 (x t + a • b t)) 0 *
        Real.sin (P.total he u (V.curve s) 1 (x t) + r) = 0 := by
  obtain ⟨I, hI⟩ : ∃ I : ℝ × ℝ → ℝ, I = fun q => ∫ t, m t * Real.cos (P.total he u (V.curve q.1) 1
      (x t) + q.2) - κ t * deriv (fun a : ℝ => P.total he u (V.curve q.1) 1 (x t + a • b t)) 0 *
        Real.sin (P.total he u (V.curve q.1) 1 (x t) + q.2) := ⟨_, rfl⟩
  have hIc : Continuous I := hI ▸ P.continuous_integral he V hu hx hx0 hb hm hmi hκ hκi
  have h1 (j : ℕ) : I (p j) = 0 := by
    rw [hI]
    refine (mul_eq_zero.1 ((integral_const_mul _ _).symm.trans ((integral_congr_ae
      (ae_of_all _ fun t => ?_)).trans (h j)))).resolve_left Real.two_pi_pos.ne'
    have h2 (a : ℝ) : (x t + a • b t).2 = 0 := by simp [hx0, hb0]
    obtain ⟨G, hG⟩ := P.exists_isPhaseFunction he hu (isSmoothFunctionFamily_const (P := ℝ)
      (V.isSmoothFunctionFamily_curve.contMDiff (p j).1)) (w := fun _ => 1) contDiff_const
    have h3 := ((hG.contDiff he (s := fun _ => 0) contDiff_const (isSmoothFamily_add_smul
      (isSmoothField_slice hx t) (isSmoothField_slice hb t))).differentiable
        (by simp) 0).hasDerivAt
    simp only [P.wave_eq_of_snd_eq_zero he V _ (h2 _), P.wave_eq_of_snd_eq_zero he V _ (hx0 t)]
    rw [((h3.add_const (p j).2).cos.const_mul (2 * π)).deriv]
    simp
    ring
  have h2 : Function.Periodic (fun r => I (s, r)) (2 * π) := fun r => by
    simp only [hI, ← add_assoc, Real.cos_add_two_pi, Real.sin_add_two_pi]
  obtain ⟨r', hr, h3⟩ := h2.exists_mem_Ico Real.two_pi_pos r (-π)
  refine (congrFun hI (s, r)).symm.trans (h3.trans ?_)
  exact (isClosed_eq hIc continuous_const).closure_subset_iff.2 (range_subset_iff.2 h1)
    (hp ⟨hs, hr.1, by linarith [hr.2]⟩)

/-- The oscillatory integrals for all combinations of the test functions. -/
private theorem integral_sum_eq_zero_of_wave {R : ℝ} (hR : ∀ t, fieldNorm e 0 (x t) ≤ R)
    (c : ℕ →₀ ℝ) (r : ℝ) :
    ∫ t, m t * Real.cos (c.sum (fun n s => s * P.total he u (V.seq n) 1 (x t)) + r) -
      c.sum (fun n s => s * (κ t * deriv (fun a : ℝ =>
        P.total he u (V.seq n) 1 (x t + a • b t)) 0)) *
        Real.sin (c.sum (fun n s => s * P.total he u (V.seq n) 1 (x t)) + r) = 0 := by
  have hxs := fun t => isSmoothField_slice hx t
  have hbs := fun t => isSmoothField_slice hb t
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ → ℝ, D = fun n t =>
    deriv (fun a : ℝ => P.total he u (V.seq n) 1 (x t + a • b t)) 0 := ⟨_, rfl⟩
  choose G hG using fun n => P.exists_isPhaseFunction he hu (isSmoothFunctionFamily_const (P := ℝ)
    (V.contMDiff_seq n)) (w := fun _ => 1) contDiff_const
  have hT (n : ℕ) : Continuous fun t => P.total he u (V.seq n) 1 (x t) :=
    ((hG n).contDiff he (s := fun _ => 0) contDiff_const hx).continuous
  have h1 := integral_cos_sin_eq_zero_of_rational (μ := volume)
    (y := fun n t => P.total he u (V.seq n) 1 (x t)) (w := fun n t => κ t * D n t) (m := m)
    (fun n => (hT n).aestronglyMeasurable) (fun n => (P.exists_abs_total_le he hu hx
      (V.contMDiff_seq n) hR).imp fun C hC t => hC 1 t (by simp)) (fun n => ?_) hmi
        (fun c => ?_) c r
  · simpa only [hD] using h1
  · exact hD ▸ (P.integrable_mul_deriv he hu hx (V.contMDiff_seq n) hb hκ hκi hR).2
  · obtain ⟨τ₀, h0, h2⟩ := P.exists_total_curve_eq he hu V c
    refine ⟨τ₀, h0, fun τ hτ r => ?_⟩
    obtain ⟨s, hs, h3⟩ := h2 τ hτ
    refine .trans (integral_congr_ae (ae_of_all _ fun t => ?_))
      (P.integral_eq_zero_of_wave he V hu hp hx hx0 hb hm hmi hκ hκi hb0 h hs r)
    have h4 : deriv (fun a : ℝ => P.total he u (V.curve s) 1 (x t + a • b t)) 0 =
        τ * c.sum fun n r => r * D n t := by
      have h5 (n : ℕ) : HasDerivAt (fun a : ℝ => P.total he u (V.seq n) 1 (x t + a • b t))
          (D n t) 0 := by
        rw [hD]
        exact (((hG n).contDiff he (s := fun _ => 0) contDiff_const (isSmoothFamily_add_smul
          (hxs t) (hbs t))).differentiable (by simp) 0).hasDerivAt
      simp only [h3 _ _ (isSmoothField_add_smul (hxs t) (hbs t) _)]
      exact ((HasDerivAt.fun_sum fun n (_ : n ∈ c.support) =>
        (h5 n).const_mul (c n : ℝ)).const_mul τ).deriv
    simp only [h3 _ _ (hxs t), h4, Finsupp.mul_sum, mul_left_comm (κ t)]

end Integrals

/-- The integrals along a path. -/
private theorem hasDerivAt_total {v : Y → P.Test} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v) (t : ℝ) :
    HasDerivAt (fun t => P.total he u v 1 (x t))
      (deriv (fun r : ℝ => P.total he u v 1 (x t + r • timeDeriv 1 x t)) 0) t := by
  obtain ⟨G, hG⟩ := P.exists_isPhaseFunction he hu (isSmoothFunctionFamily_const (P := ℝ) hv)
    (w := fun _ => 1) contDiff_const
  rw [(hG.isGradientOf he 0 _ _ (isSmoothField_slice hx t) (isSmoothField_slice
    (MonopoleFloer.isSmoothFamily_timeDeriv hx 1) t)).deriv]
  exact (hG.isGradientOf he 0).hasDerivAt_comp he (fun n z hz => hG.isSmoothFamily he 0 hz) hx t

variable {y z : MonopoleFloer.Field Y} (hy : IsSmoothField y) (hz : IsSmoothField z)
  (hxy : TendsToField e atBot x y) (hxz : TendsToField e atTop x z) {t : ℝ}
  (hinj : ∀ s, ∀ g ∈ gaugeGroup Y, x s = gaugeField he u g (x t) → s = t)
  (himm : ∀ f, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → timeDeriv 1 x t ≠ orbitDirection he u (x t) f)
  (hends : ∀ g ∈ gaugeGroup Y, x t ≠ gaugeField he u g y ∧ x t ≠ gaugeField he u g z)
include hy hz hxy hxz hinj himm hends

/-- The curve of a path in the dual of the space of test functions. -/
private theorem exists_curve : ∃ T : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ → ℝ,
    (∀ v t, T v t = v.sum fun n s => s * P.total he u (V.seq n) 1 (x t)) ∧
      (∀ v, ContDiff ℝ ∞ (T v)) ∧ (∀ s, (∀ v, T v s = T v t) → s = t) ∧
      (∀ l : Filter ℝ, l = atBot ∨ l = atTop → ∃ ζ : (ℕ →₀ ℝ) → ℝ,
        (∀ v, Tendsto (T v) l (𝓝 (ζ v))) ∧ ∃ v, ζ v ≠ T v t) ∧ ∃ v, deriv (T v) t ≠ 0 := by
  have hxs := fun t => isSmoothField_slice hx t
  obtain ⟨R, hR⟩ := exists_forall_fieldNorm_le he hx hy hz hxy hxz 0
  choose G hG using fun n => P.exists_isPhaseFunction he hu (isSmoothFunctionFamily_const (P := ℝ)
    (V.contMDiff_seq n)) (w := fun _ => 1) contDiff_const
  have hT (v : ℕ →₀ ℝ) (t : ℝ) : Finsupp.linearCombination ℝ
      (fun n t => P.total he u (V.seq n) 1 (x t)) v t =
        v.sum fun n s => s * P.total he u (V.seq n) 1 (x t) := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  have hlim {l : Filter ℝ} {x' : MonopoleFloer.Field Y} (hx' : IsSmoothField x')
      (hl : TendsToField e l x x') (hne : ∀ g ∈ gaugeGroup Y, x t ≠ gaugeField he u g x') :
      ∃ ζ : (ℕ →₀ ℝ) → ℝ, (∀ v, Tendsto (Finsupp.linearCombination ℝ
        (fun n t => P.total he u (V.seq n) 1 (x t)) v) l (𝓝 (ζ v))) ∧ ∃ v, ζ v ≠
          Finsupp.linearCombination ℝ (fun n t => P.total he u (V.seq n) 1 (x t)) v t := by
    refine ⟨fun v => v.sum fun n s => s * P.total he u (V.seq n) 1 x', fun v => ?_, ?_⟩
    · simp only [funext (hT v), Finsupp.sum]
      refine tendsto_finsetSum _ fun n _ => .const_mul _ ?_
      obtain ⟨C, hC, h1⟩ := (hG n).exists_abs_sub_le he (isCompact_singleton (x := 0))
        (max R (fieldNorm e 0 x'))
      have h2 := ((tendsToField_iff he hxs hx').1 hl 0).const_mul C
      rw [mul_zero] at h2
      exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun s =>
        h1 0 rfl _ _ (hxs s) hx' ((hR s).trans (le_max_left _ _)) (le_max_right _ _)) h2)
    · by_contra! h
      obtain ⟨⟨g, hg, h1⟩, -⟩ := P.exists_eq_gaugeField_of_seq he hu V hx' (hxs t) norm_one
        fun n => by simpa using (h (Finsupp.single n 1)).symm
      exact hne g hg h1
  refine ⟨_, hT, fun v => ?_, fun s hs => ?_, ?_, ?_⟩
  · simp only [funext (hT v), Finsupp.sum]
    exact .sum fun n _ => contDiff_const.mul
      ((hG n).contDiff he (s := fun _ => 0) contDiff_const hx)
  · obtain ⟨⟨g, hg, h⟩, -⟩ := P.exists_eq_gaugeField_of_seq he hu V (hxs t) (hxs s) norm_one
      fun n => by simpa using hs (Finsupp.single n 1)
    exact hinj s g hg h
  · rintro l (rfl | rfl)
    exacts [hlim hy hxy fun g hg => (hends g hg).1, hlim hz hxz fun g hg => (hends g hg).2]
  · by_contra! h
    obtain ⟨⟨f, hf, hf'⟩, -⟩ := P.exists_eq_orbitDirection_of_seq he hu V (hxs t)
      (isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hx 1) t) 0 fun n => by
        have h1 := h (Finsupp.single n 1)
        rw [Finsupp.linearCombination_single, one_smul,
          (P.hasDerivAt_total he hu hx (V.contMDiff_seq n) t).deriv] at h1
        simpa using h1
    exact himm f hf hf'

include hp hx0

/-- **A function of the time is zero** if its integrals against the waves along a path of reducible
pairs vanish. -/
theorem eq_zero_of_integral_mul_wave {m : ℝ → ℝ} (hm : Continuous m) (hmi : Integrable m)
    (h : ∀ j, ∫ t, m t * P.wave he u V (p j) (x t) = 0) : m t = 0 := by
  obtain ⟨R, hR⟩ := exists_forall_fieldNorm_le he hx hy hz hxy hxz 0
  obtain ⟨T, hT, hT1, hT2, hT3, hT4⟩ := P.exists_curve he V hu hx hy hz hxy hxz hinj himm hends
  refine eq_zero_of_integral_mul_cos hT1 hm hmi (fun v r => ?_) hT2 hT3 hT4
  have h1 := P.integral_sum_eq_zero_of_wave he V hu hp hx hx0 (b := fun _ => 0) (κ := fun _ => 0)
    (isSmoothFamily_const ⟨contMDiff_const, contMDiff_const⟩) hm hmi continuous_const (by simp)
      (fun _ => rfl) (fun j => by simpa using h j) hR v r
  simpa [hT] using h1

/-- **A path of variations of reducible pairs** which is orthogonal to the waves with the weights
`m` and `κ` is tangent to the path modulo gauge. -/
theorem exists_eq_timeDeriv_add_of_reducible (hb : IsSmoothFamily b) (hb0 : ∀ t, (b t).2 = 0)
    {m κ : ℝ → ℝ} (hm : Continuous m) (hmi : Integrable m) (hκ : Continuous κ)
    (hκi : Integrable fun t => κ t * fieldNorm e 0 (b t))
    (h : ∀ j, ∫ t, m t * P.wave he u V (p j) (x t) +
      κ t * deriv (fun a : ℝ => P.wave he u V (p j) (x t + a • b t)) 0 = 0) (hκt : κ t ≠ 0) :
    ∃ (r : ℝ) (f : Y → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      b t = r • timeDeriv 1 x t + orbitDirection he u (x t) f := by
  obtain ⟨R, hR⟩ := exists_forall_fieldNorm_le he hx hy hz hxy hxz 0
  obtain ⟨T, hT, hT1, hT2, hT3, hT4⟩ := P.exists_curve he V hu hx hy hz hxy hxz hinj himm hends
  have hbs := fun t => isSmoothField_slice hb t
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ → ℝ, D = fun n t =>
    deriv (fun a : ℝ => P.total he u (V.seq n) 1 (x t + a • b t)) 0 := ⟨_, rfl⟩
  have hDi (n : ℕ) : Continuous (fun t => κ t * D n t) ∧ Integrable fun t => κ t * D n t :=
    hD ▸ P.integrable_mul_deriv he hu hx (V.contMDiff_seq n) hb hκ hκi hR
  have hW (v : ℕ →₀ ℝ) (t : ℝ) : Finsupp.linearCombination ℝ (fun n t => κ t * D n t) v t =
      v.sum fun n s => s * (κ t * D n t) := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  obtain ⟨c, hc⟩ := exists_forall_eq_deriv (W := Finsupp.linearCombination ℝ fun n t => κ t * D n t)
    hT1 (fun v => by
      simp only [funext (hW v), Finsupp.sum]
      exact continuous_finsetSum _ fun n _ => (hDi n).1.const_mul _) hm (fun v => by
      simp only [funext (hW v), Finsupp.sum]
      exact integrable_finsetSum _ fun n _ => (hDi n).2.const_mul _) hmi
      (fun v r => by
        simp only [hT, hW]
        simpa only [hD] using P.integral_sum_eq_zero_of_wave he V hu hp hx hx0 hb hm hmi hκ
          hκi hb0 h hR v r) hT2 hT3 hT4
  choose L hL _ using fun n => P.exists_clm_deriv_total he hu hx (V.contMDiff_seq n) (hbs t) t
  have hs : IsSmoothField (κ t • b t + -c • timeDeriv 1 x t) := by
    have h1 := isSmoothField_smul (hbs t) (κ t)
    have h2 := isSmoothField_smul (isSmoothField_slice
      (MonopoleFloer.isSmoothFamily_timeDeriv hx 1) t) (-c)
    exact ⟨h1.1.add h2.1, h1.2.add h2.2⟩
  obtain ⟨⟨f, hf, hf'⟩, -⟩ := P.exists_eq_orbitDirection_of_seq he hu V
    (isSmoothField_slice hx t) hs 0 fun n => by
      have h1 := hc (Finsupp.single n 1)
      have h2 : T (Finsupp.single n 1) = fun t => P.total he u (V.seq n) 1 (x t) := by
        funext t
        simp [hT]
      rw [h2, (P.hasDerivAt_total he hu hx (V.contMDiff_seq n) t).deriv] at h1
      have h3 := hL n (1, 0, 0)
      have h4 := hL n (0, 1, 0)
      have h5 := hL n (κ t, -c, 0)
      have h6 : ((κ t, -c, 0) : ℝ × ℝ × ℝ) = κ t • (1, 0, 0) - c • (0, 1, 0) := by
        ext <;> simp
      simp only [Finsupp.linearCombination_single, one_smul, hD] at h1
      simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_smul, zero_smul, add_zero,
        zero_add] at h3 h4 h5 ⊢
      rw [h5, h6, map_sub, map_smul, map_smul, ← h3, ← h4, smul_eq_mul, smul_eq_mul, h1, sub_self]
  refine ⟨(κ t)⁻¹ * c, (κ t)⁻¹ • f, ((κ t)⁻¹ • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp hf, ?_⟩
  rw [← smul_orbitDirection he u _ hf, ← hf', smul_add, smul_smul, inv_mul_cancel₀ hκt]
  module

end FurtherProofs.MonopoleKnot.PhaseAtlas
