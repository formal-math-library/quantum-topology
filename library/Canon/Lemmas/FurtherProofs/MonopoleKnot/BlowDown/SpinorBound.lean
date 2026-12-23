/-
The spinor part of a tame perturbation is bounded by the spinor, uniformly along smooth paths.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Functional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.PathFamilies

/-!
# The spinor part of a tame perturbation

A tame perturbation `q` is invariant under the gauge transformation `-1`, so the spinor part of
`q (a, Φ)` vanishes where `Φ` does.  Its `L²` norm is at most a multiple of that of `Φ`, and along
a smooth path the multiple can be taken constant for a short time.

## Main results

* `FurtherProofs.MonopoleKnot.exists_fieldNorm_sub_le`: a tame perturbation is Lipschitz along
  smooth paths.
* `FurtherProofs.MonopoleKnot.apply_snd_eq_zero`: the spinor part vanishes where `Φ` does.
* `FurtherProofs.MonopoleKnot.exists_integral_spinor_le`: the bound along smooth paths.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- The derivative of a smooth map, slice by slice, along a smooth path is a smooth path. -/
theorem isSmoothFamily_slicewiseDerivative (hq : IsSmoothMap q)
    {h z : ℝ → MonopoleFloer.Field Y} (hh : IsSmoothFamily h) (hz : IsSmoothFamily z) :
    IsSmoothFamily (slicewiseDerivative q ![h] z) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : (ℝ × ℝ) × Y => (p.1.1, p.2) :=
    (contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h2 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : (ℝ × ℝ) × Y => p.1.2 :=
    contDiff_snd.contMDiff.comp contMDiff_fst
  have h3 : IsSmoothFamily fun p : ℝ × ℝ => z p.1 + p.2 • h p.1 :=
    ⟨(hz.1.comp h1).add (h2.smul (hh.1.comp h1)), (hz.2.comp h1).add (h2.smul (hh.2.comp h1))⟩
  have h4 := isSmoothFamily_timeDeriv_family (Z := fun t s => q (z t + s • h t))
    (hq.isSmoothFamily h3) 1
  have h5 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × Y => ((p.1, (0 : ℝ)), p.2) :=
    ((contDiff_id.prodMk contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h6 : ∀ t, slicewiseDerivative q ![h] z t = timeDeriv 1 (fun s => q (z t + s • h t)) 0 :=
    fun t => by rw [timeDeriv_one]; rfl
  exact ⟨(h4.1.comp h5).congr fun p => by rw [h6]; rfl,
    (h4.2.comp h5).congr fun p => by rw [h6]; rfl⟩

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The slices of a smooth path are smooth. -/
theorem isSmoothField_slice {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {z : P → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) (t : P) :
    IsSmoothField (z t) :=
  ⟨hz.1.comp (contMDiff_const.prodMk contMDiff_id), hz.2.comp (contMDiff_const.prodMk contMDiff_id)⟩

omit [CompactSpace Y] in
/-- The square of the norm of order zero of a path. -/
theorem pathNormNat_zero_sq (z : ℝ → MonopoleFloer.Field Y) :
    pathNormNat e 0 z ^ 2 = ∫ t in Icc (0 : ℝ) 1, fieldNorm e 0 (z t) ^ 2 := by
  rw [pathNormNat, Real.sq_sqrt (Finset.sum_nonneg fun j _ => integral_nonneg fun t => sq_nonneg _)]
  simp [timeDeriv]

include he in
/-- The square of the norm of order zero of a sum of pairs. -/
theorem fieldNorm_zero_sq_le {a b : MonopoleFloer.Field Y} (ha : IsSmoothField a)
    (hb : IsSmoothField b) :
    fieldNorm e 0 a ^ 2 ≤ 2 * fieldNorm e 0 (a - b) ^ 2 + 2 * fieldNorm e 0 b ^ 2 := by
  have hN : ∀ {x : MonopoleFloer.Field Y}, IsSmoothField x →
      Integrable (fun y => ‖x.2 y‖ ^ 2 + ∑ i, x.1 y i ^ 2) (frameVolume e) := fun hx =>
    integrable_frameVolume he ((hx.2.continuous.norm.fun_pow 2).add
      (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hx.1.continuous).pow 2))
  have hab : IsSmoothField (a - b) := ⟨ha.1.sub hb.1, ha.2.sub hb.2⟩
  rw [fieldNorm_zero_sq, fieldNorm_zero_sq, fieldNorm_zero_sq, ← integral_const_mul,
    ← integral_const_mul, ← integral_add ((hN hab).const_mul 2) ((hN hb).const_mul 2)]
  refine integral_mono (hN ha) (((hN hab).const_mul 2).add ((hN hb).const_mul 2)) fun y => ?_
  have h1 : ‖a.2 y‖ ≤ ‖a.2 y - b.2 y‖ + ‖b.2 y‖ := norm_le_norm_sub_add _ _
  simp only [Fin.sum_univ_three, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  nlinarith [sq_nonneg (‖a.2 y - b.2 y‖ - ‖b.2 y‖), norm_nonneg (a.2 y), norm_nonneg (b.2 y),
    norm_nonneg (a.2 y - b.2 y), sq_nonneg (a.1 y 0 - 2 * b.1 y 0),
    sq_nonneg (a.1 y 1 - 2 * b.1 y 1), sq_nonneg (a.1 y 2 - 2 * b.1 y 2)]

include he in
/-- The square of the norm of order zero of a sum of paths. -/
theorem pathNormNat_zero_sq_le {a b : ℝ → MonopoleFloer.Field Y} (ha : IsSmoothFamily a)
    (hb : IsSmoothFamily b) :
    pathNormNat e 0 a ^ 2 ≤ 2 * pathNormNat e 0 (a - b) ^ 2 + 2 * pathNormNat e 0 b ^ 2 := by
  have hab : IsSmoothFamily (a - b) := ⟨ha.1.sub hb.1, ha.2.sub hb.2⟩
  have hi : ∀ {x : ℝ → MonopoleFloer.Field Y}, IsSmoothFamily x →
      IntegrableOn (fun t => fieldNorm e 0 (x t) ^ 2) (Icc 0 1) := fun hx =>
    (continuous_fieldNorm_sq he hx 0).integrableOn_Icc
  rw [pathNormNat_zero_sq, pathNormNat_zero_sq, pathNormNat_zero_sq, ← integral_const_mul,
    ← integral_const_mul, ← integral_add ((hi hab).const_mul 2) ((hi hb).const_mul 2)]
  exact integral_mono (hi ha) (((hi hab).const_mul 2).add ((hi hb).const_mul 2)) fun t =>
    fieldNorm_zero_sq_le he (isSmoothField_slice ha t) (isSmoothField_slice hb t)

include he in
/-- **The change of a smooth map** along a variation is bounded by the derivatives on the
segment. -/
theorem fieldNorm_sub_sq_le (hq : IsSmoothMap q) {x v : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (hv : IsSmoothField v) :
    fieldNorm e 0 (q (x + v) - q x) ^ 2 ≤
      pathNormNat e 0 (slicewiseDerivative q ![fun _ => v] fun τ => x + τ • v) ^ 2 := by
  have hxv : IsSmoothField (x + v) := ⟨hx.1.add hv.1, hx.2.add hv.2⟩
  set z : ℝ → MonopoleFloer.Field Y := fun τ => x + τ • v with hz
  set P : MonopoleFloer.Field Y := q (x + v) - q x with hP
  set P' : MonopoleFloer.Field Y := (fun y k => 4 * P.1 y k, P.2) with hP'
  have hPs : IsSmoothField P :=
    ⟨(isSmoothField_apply hq hxv).1.sub (isSmoothField_apply hq hx).1,
      (isSmoothField_apply hq hxv).2.sub (isSmoothField_apply hq hx).2⟩
  have hP's : IsSmoothField P' :=
    ⟨((4 : ℝ) • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hPs.1, hPs.2⟩
  have hzs : IsSmoothFamily z := isSmoothFamily_add_smul hx hv
  have hD := isSmoothFamily_slicewiseDerivative hq (isSmoothFamily_const (P := ℝ) hv) hzs
  have hN : ∀ {x : MonopoleFloer.Field Y}, IsSmoothField x →
      Integrable (fun y => ‖x.2 y‖ ^ 2 + ∑ i, x.1 y i ^ 2) (frameVolume e) := fun hx =>
    integrable_frameVolume he ((hx.2.continuous.norm.fun_pow 2).add
      (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hx.1.continuous).pow 2))
  have hle : ∀ {d : MonopoleFloer.Field Y}, IsSmoothField d →
      fieldInner e d P' ≤ (fieldNorm e 0 d ^ 2 + fieldNorm e 0 P ^ 2) / 2 := fun {d} hd => by
    rw [fieldNorm_zero_sq, fieldNorm_zero_sq, ← integral_add (hN hd) (hN hPs), ← integral_div,
      fieldInner]
    refine integral_mono (integrable_frameVolume he (continuous_fieldInner hd hP's))
      (((hN hd).add (hN hPs)).div_const 2) fun y => ?_
    have h := real_inner_le_norm (d.2 y) (P.2 y)
    simp only [hP', Fin.sum_univ_three]
    nlinarith [sq_nonneg (‖d.2 y‖ - ‖P.2 y‖), sq_nonneg (d.1 y 0 - P.1 y 0),
      sq_nonneg (d.1 y 1 - P.1 y 1), sq_nonneg (d.1 y 2 - P.1 y 2)]
  have hd : ∀ τ, HasDerivAt (fun s => fieldInner e (q (z s)) P')
      (fieldInner e (slicewiseDerivative q ![fun _ => v] z τ) P') τ := fun τ => by
    have h := hasDerivAt_fieldInner he hq (isSmoothField_slice hzs τ) hv hP's
    rw [← sub_self τ] at h
    refine (h.comp_sub_const τ τ).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [hz, add_assoc, ← add_smul, add_sub_cancel]
  have hc : Continuous fun τ => fieldInner e (slicewiseDerivative q ![fun _ => v] z τ) P' :=
    (contDiff_fieldInner he hD (isSmoothFamily_const hP's)).continuous
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun τ _ => hd τ) (hc.intervalIntegrable _ _)
  have he1 : fieldInner e (q (z 1)) P' - fieldInner e (q (z 0)) P' = fieldNorm e 0 P ^ 2 := by
    have h1 := isSmoothField_apply hq (isSmoothField_slice hzs 1)
    have h0 := isSmoothField_apply hq (isSmoothField_slice hzs 0)
    rw [fieldInner, fieldInner, fieldNorm_zero_sq,
      ← integral_sub (integrable_frameVolume he (continuous_fieldInner h1 hP's))
        (integrable_frameVolume he (continuous_fieldInner h0 hP's))]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hz, hP', hP, one_smul, zero_smul, add_zero, ← real_inner_self_eq_norm_sq,
      Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Fin.sum_univ_three, inner_sub_left]
    ring
  rw [he1, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hftc
  have hi : IntegrableOn
      (fun τ => fieldNorm e 0 (slicewiseDerivative q ![fun _ => v] z τ) ^ 2) (Icc (0 : ℝ) 1) :=
    (continuous_fieldNorm_sq he hD 0).integrableOn_Icc
  have hk : IntegrableOn (fun _ : ℝ => fieldNorm e 0 P ^ 2) (Icc (0 : ℝ) 1) := integrable_const _
  have hle := setIntegral_mono_on (μ := volume) hc.integrableOn_Icc ((hi.add hk).div_const 2)
    measurableSet_Icc fun τ _ => hle (isSmoothField_slice hD τ)
  simp only [Pi.add_apply] at hle
  rw [hftc, integral_div, integral_add hi hk, ← pathNormNat_zero_sq, setIntegral_const] at hle
  simp only [measureReal_def, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one,
    one_smul] at hle
  linarith

variable {he} {u : (x : Y) → TangentSpace (𝓡 3) x} [T2Space Y]

/-- The spinor part of a tame perturbation vanishes at reducible pairs. -/
theorem apply_snd_eq_zero (hq : IsTame he u q) (hu : ∀ y, u y ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {a : Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) : (q (a, 0)).2 = 0 := by
  have hg : (fun _ => (-1 : ℂ)) ∈ gaugeGroup Y := const_mem_gaugeGroup (by simp)
  have h := apply_gaugeField_of_isTame hq hu hn hg (x := (a, 0)) ⟨ha, contMDiff_const⟩
  have h1 : gaugeField he u (fun _ => (-1 : ℂ)) (a, 0) = (a, 0) := by
    refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
    · have h0 : frameDeriv e k (fun _ : Y => (-1 : ℂ)) y = 0 := by simp [frameDeriv]; rfl
      simp [gaugeField, h0]
    · simp [gaugeField, spinorSMul]
  rw [h1] at h
  funext y
  have h2 := congrFun (congrArg Prod.snd h) y
  simp only [turnField, spinorSMul, Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im,
    neg_zero, zero_smul, sub_zero] at h2
  have h3 : (2 : ℝ) • (q (a, 0)).2 y = 0 := by
    rw [two_smul]
    nth_rw 1 [h2]
    simp
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

/-- **A tame perturbation is Lipschitz along smooth paths**, with one constant for a short time. -/
theorem exists_fieldNorm_sub_le (hq : IsTame he u q) {z z' : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) (hz' : IsSmoothFamily z') (t : ℝ) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝 t, fieldNorm e 0 (q (z s) - q (z' s)) ^ 2 ≤
      C * fieldNorm e 0 (z s - z' s) ^ 2 := by
  set v : ℝ → ℝ → MonopoleFloer.Field Y := fun s _ => z s - z' s with hv
  set S : ℝ → ℝ → MonopoleFloer.Field Y := fun s τ => z' s + τ • (z s - z' s) with hS
  have hw : IsSmoothFamily fun s => z s - z' s := ⟨hz.1.sub hz'.1, hz.2.sub hz'.2⟩
  have hvs : ∀ s, IsSmoothFamily (v s) := fun s => isSmoothFamily_const (isSmoothField_slice hw s)
  have hSs : ∀ s, IsSmoothFamily (S s) := fun s =>
    isSmoothFamily_add_smul (isSmoothField_slice hz' s) (isSmoothField_slice hw s)
  have hv0 : ∀ s, pathNormNat e 0 (v s) ^ 2 = fieldNorm e 0 (z s - z' s) ^ 2 := fun s => by
    rw [pathNormNat_zero_sq]
    simp [hv]
  have key : ∃ C : ℝ, ∀ᶠ s in 𝓝 t, pathNormNat e 0 (slicewiseDerivative q ![v s] (S s)) ^ 2 ≤
      C * pathNormNat e 0 (v s) ^ 2 := by
    by_contra! hcon
    have hex : ∀ n : ℕ, ∃ s, n * pathNormNat e 0 (v s) ^ 2 <
        pathNormNat e 0 (slicewiseDerivative q ![v s] (S s)) ^ 2 ∧ dist s t < 1 / (n + 1) :=
      fun n => ((hcon n).and_eventually (Metric.ball_mem_nhds t Nat.one_div_pos_of_nat)).exists
    choose s hs hst using hex
    have hlim : Tendsto s atTop (𝓝 t) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero
      (fun _ => dist_nonneg) (fun n => (hst n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    have hfam : IsSmoothFamily fun p : (ℝ × ℝ) × ℝ => (S p.1.1 - S p.1.2) p.2 := by
      have h1 : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ContMDiff (𝓘(ℝ, (ℝ × ℝ) × ℝ).prod (𝓡 3))
          (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : ((ℝ × ℝ) × ℝ) × Y => (f p.1.1, p.2) := fun hf =>
        ((hf.comp contDiff_fst).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
      have h2 : ContMDiff (𝓘(ℝ, (ℝ × ℝ) × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
          fun p : ((ℝ × ℝ) × ℝ) × Y => p.1.2 := contDiff_snd.contMDiff.comp contMDiff_fst
      exact ⟨((hz'.1.comp (h1 contDiff_fst)).add (h2.smul (hw.1.comp (h1 contDiff_fst)))).sub
          ((hz'.1.comp (h1 contDiff_snd)).add (h2.smul (hw.1.comp (h1 contDiff_snd)))),
        ((hz'.2.comp (h1 contDiff_fst)).add (h2.smul (hw.2.comp (h1 contDiff_fst)))).sub
          ((hz'.2.comp (h1 contDiff_snd)).add (h2.smul (hw.2.comp (h1 contDiff_snd))))⟩
    have hcau : Tendsto (fun p : ℕ × ℕ => pathNormNat e 2 (S (s p.1) - S (s p.2))) atTop
        (𝓝 0) := by
      have h1 := (continuous_pathNormNat_family he (Z := fun p : ℝ × ℝ => S p.1 - S p.2) hfam
        2).tendsto (t, t)
      have h2 : pathNormNat e 2 (S t - S t) = 0 := by
        rw [sub_self]
        simp [pathNormNat, timeDeriv, fieldNorm, derivNormSq_const_zero]
      rw [h2, nhds_prod_eq] at h1
      have h3 := h1.comp (hlim.prodMap hlim)
      rwa [prod_atTop_atTop_eq] at h3
    obtain ⟨hb, hc⟩ := hq.derivative_sobolev 2 le_rfl 0 (Nat.zero_le 2) 0
    obtain ⟨⟨n₁, n₂⟩, hN⟩ := eventually_atTop.1
      (hc (fun i => S (s i)) (fun i => hSs _) hcau 1 one_pos)
    obtain ⟨C, hC⟩ := hb (S (s (max n₁ n₂))) (hSs _)
    obtain ⟨n, hn⟩ := exists_nat_ge (2 + 2 * C ^ 2)
    set m := max n (max n₁ n₂)
    have hvm : ∀ i, IsSmoothFamily ((![v (s m)] : Fin 1 → ℝ → MonopoleFloer.Field Y) i) :=
      fun i => by simpa using hvs (s m)
    have h0 : ∀ z : ℝ → MonopoleFloer.Field Y, 0 ≤ pathNormNat e 0 z := fun z => Real.sqrt_nonneg _
    have hp : ∏ i : Fin (0 + 1), (Fin.cons (pathNormNat e 0) fun _ : Fin 0 => pathNormNat e 2 :
        Fin (0 + 1) → (ℝ → MonopoleFloer.Field Y) → ℝ) i
          ((![v (s m)] : Fin 1 → ℝ → MonopoleFloer.Field Y) i) = pathNormNat e 0 (v (s m)) :=
      Fin.prod_univ_one _
    have h1 := hN (m, max n₁ n₂) ⟨(le_max_left _ _).trans (le_max_right _ _), le_max_right _ _⟩
      ![v (s m)] hvm
    have h2 := hC ![v (s m)] hvm
    rw [hp] at h1 h2
    have h3 := pathNormNat_zero_sq_le he
      (isSmoothFamily_slicewiseDerivative hq.smooth (hvs (s m)) (hSs (s m)))
      (isSmoothFamily_slicewiseDerivative hq.smooth (hvs (s m)) (hSs (s (max n₁ n₂))))
    have h4 := pow_le_pow_left₀ (h0 _) h1 2
    have h5 := pow_le_pow_left₀ (h0 _) h2 2
    have h6 := hs m
    have h7 : (2 + 2 * C ^ 2) * pathNormNat e 0 (v (s m)) ^ 2 ≤
        m * pathNormNat e 0 (v (s m)) ^ 2 :=
      mul_le_mul_of_nonneg_right (hn.trans (Nat.cast_le.2 (le_max_left _ _))) (sq_nonneg _)
    rw [mul_pow] at h5
    rw [one_mul] at h4
    linarith
  obtain ⟨C, hC⟩ := key
  refine ⟨C, hC.mono fun s hs => ?_⟩
  rw [← hv0]
  have h := fieldNorm_sub_sq_le he hq.smooth (isSmoothField_slice hz' s) (isSmoothField_slice hw s)
  rw [add_sub_cancel] at h
  exact h.trans hs

/-- **The spinor part of a tame perturbation is bounded by the spinor**, with one constant for a
short time along a smooth path. -/
theorem exists_integral_spinor_le (hq : IsTame he u q) (hu : ∀ y, u y ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) (t : ℝ) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝 t, ∫ y, ‖(q (z s)).2 y‖ ^ 2 ∂frameVolume e ≤
      C * ∫ y, ‖(z s).2 y‖ ^ 2 ∂frameVolume e := by
  have hz' : IsSmoothFamily fun s => ((z s).1, (0 : Y → ℍ[ℝ])) := ⟨hz.1, contMDiff_const⟩
  obtain ⟨C, hC⟩ := exists_fieldNorm_sub_le hq hz hz' t
  refine ⟨C, hC.mono fun s hs => le_trans ?_ (hs.trans_eq ?_)⟩
  · have h1 := isSmoothField_apply hq.smooth (isSmoothField_slice hz s)
    have h2 := isSmoothField_apply hq.smooth (isSmoothField_slice hz' s)
    have h3 := apply_snd_eq_zero hq hu hn (isSmoothField_slice hz s).1
    have h4 : IsSmoothField (q (z s) - q ((z s).1, 0)) := ⟨h1.1.sub h2.1, h1.2.sub h2.2⟩
    rw [fieldNorm_zero_sq]
    refine integral_mono (integrable_frameVolume he (h1.2.continuous.norm.fun_pow 2))
      (integrable_frameVolume he ((h4.2.continuous.norm.fun_pow 2).add (continuous_finsetSum _
        fun i _ => ((continuous_apply i).comp h4.1.continuous).pow 2))) fun y => ?_
    simp only [Prod.snd_sub, h3, sub_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)
  · rw [fieldNorm_zero_sq]
    simp

end FurtherProofs.MonopoleKnot
