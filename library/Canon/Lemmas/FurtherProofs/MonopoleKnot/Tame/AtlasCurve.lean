/-
Pairs and variations with the same integrals against a dense sequence of functions.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Classes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Orbits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.AtlasFunctions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.AtlasTangent
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.ParameterCurve
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PhaseGradient
import Canon.Lemmas.SeibergWitten.Generic.FreeAction
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Integrals against a dense sequence

The integrals of a phase atlas against a dense sequence of functions determine those against all
smooth functions.  So they determine a pair up to gauge transformations, and a variation that does
not change them is tangent to the gauge orbit.

## Main results

* `FurtherProofs.MonopoleKnot.PhaseAtlas.exists_eq_gaugeField_of_seq`: pairs.
* `FurtherProofs.MonopoleKnot.PhaseAtlas.exists_eq_orbitDirection_of_seq`: variations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ComplexConjugate Topology
open MeasureTheory Set Manifold MonopoleFloer SeibergWitten Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- Functions with the same integrals against a dense sequence have the same integrals against all
smooth functions. -/
theorem DenseCurve.integral_eq {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (V : DenseCurve Y E)
    (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) (B : E →L[ℝ] E' →L[ℝ] ℝ) {R R' : Y → E'}
    (hR : Continuous R) (hR' : Continuous R')
    (h : ∀ n, ∫ y, B (V.seq n y) (R y) ∂frameVolume e = ∫ y, B (V.seq n y) (R' y) ∂frameVolume e)
    {v : Y → E} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ v) :
    ∫ y, B (v y) (R y) ∂frameVolume e = ∫ y, B (v y) (R' y) ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hd : Continuous fun y => R y - R' y := by fun_prop
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hd.continuousOn
  have hi : ∀ {v : Y → E}, Continuous v → ∀ {R : Y → E'}, Continuous R →
      Integrable (fun y => B (v y) (R y)) (frameVolume e) :=
    fun hv _ hR => integrable_frameVolume he ((B.continuous.comp hv).clm_apply hR)
  have h0 : ∀ {v : Y → E}, Continuous v → ∫ y, B (v y) (R y - R' y) ∂frameVolume e =
      ∫ y, B (v y) (R y) ∂frameVolume e - ∫ y, B (v y) (R' y) ∂frameVolume e := fun hv => by
    simp only [map_sub]
    exact integral_sub (hi hv hR) (hi hv hR')
  have h1 : ∀ ε > 0, ‖∫ y, B (v y) (R y - R' y) ∂frameVolume e‖ ≤
      ε * (‖B‖ * C * (frameVolume e).real univ) := fun ε hε => by
    obtain ⟨n, hn⟩ := V.exists_norm_sub_le v hv ε hε
    have hs := (V.contMDiff_seq n).continuous
    rw [← norm_neg, ← zero_sub, ← sub_eq_zero.2 (h n), ← h0 hs,
      ← integral_sub (hi hs hd) (hi hv.continuous hd)]
    refine (norm_integral_le_of_norm_le_const (C := ‖B‖ * ε * C) (ae_of_all _ fun y => ?_)).trans_eq
      (by ring)
    rw [← sub_apply, ← map_sub]
    exact (B.le_opNorm₂ _ _).trans (by gcongr; exacts [hn y, hC y trivial])
  have h2 : Tendsto (fun ε => ε * (‖B‖ * C * (frameVolume e).real univ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const _ |>.mono_left nhdsWithin_le_nhds
  rw [← sub_eq_zero, ← h0 hv.continuous]
  exact norm_le_zero_iff.1 (ge_of_tendsto h2 (eventually_mem_nhdsWithin.mono h1))

namespace PhaseAtlas

variable (P : PhaseAtlas e) (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)

include he in
/-- The smoothing operators vanish on the zero form. -/
theorem phase_zero (k : Fin P.card) (y : Y) : P.phase k (fun _ _ => 0) y = 0 := by
  have h1 := congrFun ((P.isSmoothing_phase k).map_smul he
    (contMDiff_const (c := (0 : Fin 3 → ℝ))) 0) y
  rwa [smul_zero, zero_mul] at h1

variable {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
    ∀ x, u x ≠ 0)
include hu

/-- The sum of the integrals is the integral of a product of the test function with a function of
the pair. -/
theorem exists_total_eq_integral :
    ∃ (B : P.Test →L[ℝ] P.Test →L[ℝ] ℝ) (R : MonopoleFloer.Field Y → Y → P.Test),
      (∀ z : ℝ → MonopoleFloer.Field Y, IsSmoothFamily z →
        IsSmoothFunctionFamily fun s => R (z s)) ∧ ∀ v x, Continuous v → IsSmoothField x →
          P.total he u v 1 x = ∫ y, B (v y) (R x y) ∂frameVolume e := by
  have hn := contMDiff_direction he u hu.1 hu.2
  let B : P.Test →ₗ[ℝ] P.Test →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun v w => ∑ k, (∑ i, v.1 k i * w.1 k i + ⟪v.2.1 k, w.2.1 k⟫ +
      ∑ l, (v.2.2 k l * w.2.2 k l).re))
    (fun _ _ _ => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, inner_add_left, Complex.add_re,
        Finset.sum_add_distrib]
      ring)
    (fun _ _ _ => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
        smul_mul_assoc, Complex.smul_re, inner_smul_left, RCLike.conj_to_real, mul_add,
        Finset.mul_sum])
    (fun _ _ _ => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, inner_add_right, Complex.add_re,
        Finset.sum_add_distrib]
      ring)
    (fun _ _ _ => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_left_comm,
        mul_smul_comm, Complex.smul_re, inner_smul_right, mul_add, Finset.mul_sum])
  let R (x : MonopoleFloer.Field Y) (y : Y) : P.Test :=
    (fun k i => P.weight k y * (x.1 y i - frameDeriv e i (P.phase k x.1) y),
      fun k => P.weight k y • spinorSMul (direction he u y) (P.factor k x.1 y) (x.2 y),
      fun k l => (P.weight k y * P.weight l y) • (P.factor k x.1 y * (P.factor l x.1 y)⁻¹))
  have hR : ∀ z : ℝ → MonopoleFloer.Field Y, IsSmoothFamily z →
      IsSmoothFunctionFamily fun s => R (z s) := fun z hz => by
    have ha : IsSmoothFunctionFamily fun s => (z s).1 := hz.1
    have hΦ : IsSmoothFunctionFamily fun s => (z s).2 := hz.2
    have hζ := fun k => isSmoothFunctionFamily_const (P := ℝ) (P.contMDiff_weight k)
    have h1 : IsSmoothFunctionFamily fun s y => (R (z s) y).1 :=
      contMDiff_pi_space.2 fun k => contMDiff_pi_space.2 fun i =>
        (hζ k).smul (P.isSmoothFunctionFamily_sub_frameDeriv he k ha i)
    have h2 : IsSmoothFunctionFamily fun s y => (R (z s) y).2.1 := contMDiff_pi_space.2 fun k =>
      (hζ k).smul (P.isSmoothFunctionFamily_spinorSMul he hn k ha hΦ)
    have h3 : IsSmoothFunctionFamily fun s y => (R (z s) y).2.2 :=
      contMDiff_pi_space.2 fun k => contMDiff_pi_space.2 fun l =>
        ((hζ k).smul (hζ l)).smul (P.isSmoothFunctionFamily_factor_mul_inv he k l ha)
    exact h1.prodMk_space (h2.prodMk_space h3)
  refine ⟨B.toContinuousBilinearMap, R, hR, fun v x hv hx => ?_⟩
  have hc : Continuous (R x) := ((hR _ (isSmoothFamily_const hx)).contMDiff 0).continuous
  have h0 : ∀ (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]), spinorSMul n 1 ψ = ψ := fun n ψ => by simp [spinorSMul]
  have hi : ∀ {f : Y → ℝ}, Continuous f → Integrable f (frameVolume e) := integrable_frameVolume he
  simp only [total, form, spinor, transition, h0]
  change _ = ∫ y, ∑ k, (∑ i, (v y).1 k i * (R x y).1 k i + ⟪(v y).2.1 k, (R x y).2.1 k⟫ +
      ∑ l, ((v y).2.2 k l * (R x y).2.2 k l).re) ∂frameVolume e
  have h1 : ∀ k, Integrable (fun y => ∑ i, (v y).1 k i * (R x y).1 k i) (frameVolume e) :=
    fun k => hi (by fun_prop)
  have h2 : ∀ k, Integrable (fun y => ⟪(v y).2.1 k, (R x y).2.1 k⟫) (frameVolume e) :=
    fun k => hi (by fun_prop)
  have h3 : ∀ k l, Integrable (fun y => ((v y).2.2 k l * (R x y).2.2 k l).re) (frameVolume e) :=
    fun k l => hi (by fun_prop)
  rw [integral_finsetSum _ fun k _ => hi (by fun_prop)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_add ((h1 k).fun_add (h2 k)) (integrable_finsetSum _ fun l _ => h3 k l),
    integral_add (h1 k) (h2 k), integral_finsetSum _ fun l _ => h3 k l]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (Finset.sum_congr rfl fun l _ => ?_) <;>
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
  · simp only [R, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  · simp only [R, inner_smul_right]
  · simp only [R, mul_smul_comm, Complex.smul_re, smul_eq_mul]

/-- Constant gauge transformations change the number in front of the spinors. -/
theorem total_gaugeField_const {a : ℂ} (ha : ‖a‖ = 1) (v : Y → P.Test) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) :
    P.total he u v 1 (gaugeField he u (fun _ => conj a) x) = P.total he u v a x := by
  rw [P.total_gaugeField he hu (const_mem_gaugeGroup (by simpa using ha)) (c := conj a)
    (fun k y _ => by simp [frameDeriv_fun_const, P.phase_zero he]) v 1 hx, Complex.conj_conj,
    one_mul]

variable (V : DenseCurve Y P.Test)

/-- **Pairs with the same integrals against a dense sequence** are gauge equivalent. -/
theorem exists_eq_gaugeField_of_seq {x x' : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hx' : IsSmoothField x') {a : ℂ} (ha : ‖a‖ = 1)
    (h : ∀ n, P.total he u (V.seq n) a x' = P.total he u (V.seq n) 1 x) :
    (∃ g ∈ gaugeGroup Y, x' = gaugeField he u g x) ∧ (x' = x → x.2 ≠ 0 → a = 1) := by
  have hn := contMDiff_direction he u hu.1 hu.2
  have ha' : ‖conj a‖ = 1 := by simpa using ha
  have hg : (fun _ : Y => conj a) ∈ gaugeGroup Y := const_mem_gaugeGroup ha'
  set x₁ := gaugeField he u (fun _ => conj a) x' with hx₁
  have hx₁s : IsSmoothField x₁ := isSmoothField_gaugeField hn hg hx'
  obtain ⟨B, R, hR, hB⟩ := P.exists_total_eq_integral he hu
  have hRc : ∀ {x}, IsSmoothField x → Continuous (R x) := fun hx =>
    ((hR _ (isSmoothFamily_const hx)).contMDiff 0).continuous
  obtain ⟨g, hg1, hg2, hg3⟩ := P.exists_eq_gaugeField he hu hx hx₁s fun v hv => by
    rw [hB v _ hv.continuous hx₁s, hB v _ hv.continuous hx]
    refine V.integral_eq he B (hRc hx₁s) (hRc hx) (fun n => ?_) hv
    have hs := (V.contMDiff_seq n).continuous
    rw [← hB _ _ hs hx₁s, ← hB _ _ hs hx, P.total_gaugeField_const he hu ha _ hx', h]
  refine ⟨⟨_, mul_mem_gaugeGroup hg1 (const_mem_gaugeGroup ha), ?_⟩, fun hxx hx0 => ?_⟩
  · rw [← gaugeField_gaugeField hu.2 (const_mem_gaugeGroup ha) hg1, ← hg3, hx₁,
      gaugeField_gaugeField hu.2 (const_mem_gaugeGroup ha) hg]
    simp only [Complex.conj_mul', ha, Complex.ofReal_one, one_pow]
    exact (gaugeField_one x').symm
  · obtain ⟨y, hy⟩ := Function.ne_iff.1 hx0
    have h2 : ∀ y i, ((g y)⁻¹ * frameDeriv e i g y).im = 0 := fun y i => by
      have h3 : x'.1 y i - 2 * ((conj a)⁻¹ * frameDeriv e i (fun _ => conj a) y).im =
          x.1 y i - 2 * ((g y)⁻¹ * frameDeriv e i g y).im :=
        congrFun (congrFun (congrArg Prod.fst hg3) y) i
      rw [hxx, frameDeriv_fun_const, mul_zero, Complex.zero_im] at h3
      linarith
    have h3 : g y = 1 := by
      obtain ⟨k, hk⟩ := P.exists_weight_ne_zero y
      simpa [h2, P.phase_zero he] using hg2 k y hk
    have h4 : spinorSMul (direction he u y) (conj a) (x'.2 y) =
        spinorSMul (direction he u y) (g y) (x.2 y) := congrFun (congrArg Prod.snd hg3) y
    rw [h3, hxx] at h4
    simpa using congrArg conj (eq_one_of_spinorSMul_eq_self ha' hy
      (h4.trans (by simp [spinorSMul])))

variable [T2Space Y]

/-- A number in front of the spinors that turns adds an orbit direction to the variation. -/
theorem deriv_total_add_orbitDirection {v : Y → P.Test} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v)
    {x h : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hh : IsSmoothField h) (b : ℝ) :
    deriv (fun r : ℝ => P.total he u v 1 (x + r • (h + orbitDirection he u x fun _ => -b))) 0 =
      deriv (fun r : ℝ =>
        P.total he u v (Complex.exp ((b * r : ℝ) * Complex.I)) (x + r • h)) 0 := by
  have hn := contMDiff_direction he u hu.1 hu.2
  have hxh : IsSmoothFamily fun r : ℝ => x + r • h := isSmoothFamily_add_smul hx hh
  have ho := isSmoothField_orbitDirection (he := he) (f := fun _ => -b) contMDiff_const hn hx
  -- the path that is turned by constant gauge transformations
  set z : ℝ → MonopoleFloer.Field Y := fun r =>
    gaugeField he u (fun _ => conj (Complex.exp ((b * r : ℝ) * Complex.I))) (x + r • h) with hz
  have hz1 : z = fun r => ((x + r • h).1, fun y => spinorSMul (direction he u y)
      (Complex.exp ((-(b * r) : ℝ) * Complex.I)) ((x + r • h).2 y)) := by
    refine funext fun r => Prod.ext (funext fun y => funext fun i => ?_) (funext fun y => ?_)
    · simp [hz, gaugeField, frameDeriv_fun_const]
    · simp [hz, gaugeField, ← Complex.exp_conj]
  have hzs : IsSmoothFamily z := by
    have hΦ : IsSmoothFunctionFamily fun r : ℝ => (x + r • h).2 := hxh.2
    have hb : ContDiff ℝ ∞ fun r => -(b * r) := by fun_prop
    rw [hz1]
    refine ⟨hxh.1, ?_⟩
    simp only [spinorSMul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_sub,
      Quaternion.mul_coe_eq_smul, mul_smul_comm]
    exact (((Real.contDiff_cos.comp hb).contMDiff.comp contMDiff_fst).smul hΦ).sub
      (((Real.contDiff_sin.comp hb).contMDiff.comp contMDiff_fst).smul (contMDiff_bilin
        (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hΦ ((imQCLM.contMDiff.comp hn).comp contMDiff_snd)))
  have h1 : timeDeriv 1 z 0 = h + orbitDirection he u x fun _ => -b := by
    rw [hz1, timeDeriv_one]
    refine Prod.ext (funext fun y => funext fun i => ?_) (funext fun y => ?_)
    · have h2 := (((hasDerivAt_id' (0 : ℝ)).smul_const (h.1 y)).const_add (x.1 y)).deriv
      simpa [orbitDirection, frameDeriv_fun_const] using congrFun h2 i
    · have h2 := ((hasDerivAt_id' (0 : ℝ)).const_mul b).neg
      refine (hasDerivAt_spinorSMul_exp (direction he u y) h2
        (((hasDerivAt_id' (0 : ℝ)).smul_const (h.2 y)).const_add (x.2 y))).deriv.trans ?_
      simp [orbitDirection, spinorSMul]
  obtain ⟨G, hG⟩ := P.exists_isPhaseFunction he hu (L := ℝ) (isSmoothFunctionFamily_const hv)
    (w := fun _ => 1) contDiff_const
  have h3 := (hG.isGradientOf he 0).hasDerivAt_comp he
    (fun n z hz => hG.isSmoothFamily he 0 hz) hzs 0
  rw [h1, show z 0 = x by simp [hz1, spinorSMul]] at h3
  rw [(hG.isGradientOf he 0 x _ hx ⟨hh.1.add ho.1, hh.2.add ho.2⟩).deriv, ← h3.deriv]
  congr 1
  funext r
  exact P.total_gaugeField_const he hu (Complex.norm_exp_ofReal_mul_I _) v
    (isSmoothField_add_smul hx hh r)

/-- **A variation that does not change the integrals against a dense sequence** is tangent to the
gauge orbit. -/
theorem exists_eq_orbitDirection_of_seq {x h : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hh : IsSmoothField h) (b : ℝ) (h0 : ∀ n, deriv (fun r : ℝ => P.total he u (V.seq n)
      (Complex.exp ((b * r : ℝ) * Complex.I)) (x + r • h)) 0 = 0) :
    (∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧ h = orbitDirection he u x f) ∧
      (h = 0 → x.2 ≠ 0 → b = 0) := by
  have hn := contMDiff_direction he u hu.1 hu.2
  have hn1 := fun y => direction_sq_add_sq_add_sq he u (hu.2 y)
  have ho := isSmoothField_orbitDirection (he := he) (f := fun _ => -b) contMDiff_const hn hx
  obtain ⟨h', hh'⟩ : ∃ h', h' = h + orbitDirection he u x fun _ => -b := ⟨_, rfl⟩
  have hx' : IsSmoothField h' := hh' ▸ ⟨hh.1.add ho.1, hh.2.add ho.2⟩
  have hl := isSmoothFamily_add_smul hx hx'
  obtain ⟨B, R, hR, hB⟩ := P.exists_total_eq_integral he hu
  have h1 : ∀ v : Y → P.Test, ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v →
      deriv (fun r : ℝ => P.total he u v 1 (x + r • h')) 0 =
        ∫ y, B (v y) (deriv (fun r : ℝ => R (x + r • h') y) 0) ∂frameVolume e := fun v hv => by
    simp only [hB v _ hv.continuous (isSmoothField_add_smul hx hx' _)]
    refine (hasDerivAt_integral he (contMDiff_bilin B (hv.comp contMDiff_snd) (hR _ hl))
      0).deriv.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
    exact ((B (v y)).hasFDerivAt.comp_hasDerivAt 0
      ((hR _ hl).differentiableAt y 0).hasDerivAt).deriv
  have h2 : ∀ v : Y → P.Test, ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v →
      deriv (fun r : ℝ => P.total he u v 1 (x + r • h')) 0 = 0 := fun v hv => by
    rw [h1 v hv, V.integral_eq he B ((hR _ hl).deriv.contMDiff 0).continuous
      (continuous_const (y := (0 : P.Test))) (fun n => ?_) hv]
    · simp
    · rw [← h1 _ (V.contMDiff_seq n), hh',
        P.deriv_total_add_orbitDirection he hu (V.contMDiff_seq n) hx hh, h0]
      simp
  refine ⟨?_, fun h3 hx0 => ?_⟩
  · obtain ⟨f, hf, hf'⟩ := P.exists_eq_orbitDirection he hu hx hx' h2
    refine ⟨fun y => f y + b, hf.add contMDiff_const, ?_⟩
    rw [eq_sub_of_add_eq (hh'.symm.trans hf')]
    refine Prod.ext (funext fun y => funext fun i => ?_) (funext fun y => ?_)
    · simp [orbitDirection, frameDeriv_fun_const, frameDeriv_fun_add e i
        (hf.mdifferentiableAt (x := y) (by simp)) (mdifferentiableAt_const (c := b))]
    · simp [orbitDirection, add_smul]
  · obtain ⟨y, hy⟩ := Function.ne_iff.1 hx0
    obtain ⟨k, hk⟩ := P.exists_weight_ne_zero y
    have ha : IsSmoothFunctionFamily fun r : ℝ => (x + r • h').1 := hl.1
    have hΦ : IsSmoothFunctionFamily fun r : ℝ => (x + r • h').2 := hl.2
    have h4 := deriv_eq_zero_of_forall_integral_inner he (P.contMDiff_weight k)
      (P.isSmoothFunctionFamily_spinorSMul he hn k ha hΦ) (t := 0) (fun U hU => by
        obtain ⟨v, hv, hv'⟩ := P.exists_total_eq_spinor he u k hU
        simp only [← hv', h2 v hv]) hk
    have h5 : h' = (0, fun y => (-b) • spinorSMul (direction he u y) Complex.I (x.2 y)) := by
      rw [hh', h3, zero_add]
      exact Prod.ext (funext fun y => funext fun i => by
        simp [orbitDirection, frameDeriv_fun_const]) rfl
    simp only [h5, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero,
      Pi.add_apply, Pi.smul_apply, spinorSMul_add, spinorSMul_smul] at h4
    rw [(((hasDerivAt_id' (0 : ℝ)).smul_const _).const_add _).deriv, one_smul, smul_eq_zero,
      neg_eq_zero] at h4
    refine h4.resolve_right fun h6 => hy ?_
    rw [← norm_eq_zero, factor, norm_spinorSMul (hn1 y) (Complex.norm_exp_ofReal_mul_I _),
      norm_spinorSMul (hn1 y) Complex.norm_I, norm_eq_zero] at h6
    exact h6

end PhaseAtlas

end FurtherProofs.MonopoleKnot
