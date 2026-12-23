/-
The isometry of the half line which carries `h' + μ h` to `h' - μ h`.
-/
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The shift of the half line

For smooth functions `h` with compact support in the half line `(0, ∞)` and `μ > 0` the functions
`h' + μ h` and `h' - μ h` have one norm in `L²`.  The first are dense and the orthogonal complement
of the second is spanned by `exp (-μ t)`.  So there is an isometry of `L²(0, ∞)` of index `-1`
which carries the first to the second.  It turns the operator `d/dt + μ` into `d/dt - μ`, up to
multiples of `exp (-μ t)`.

## Main results

* `FurtherProofs.PropertyP.exists_halfLineShift`: the isometry.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal

noncomputable section

namespace FurtherProofs.PropertyP

/-- The square integrable functions on the half line `(0, ∞)`. -/
abbrev HalfLineL2 : Type := Lp ℝ 2 ((volume : Measure ℝ).restrict (Ioi 0))

/-- The smooth functions with compact support in the half line. -/
def halfLineTests : Submodule ℝ (ℝ → ℝ) where
  carrier := {h | ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ Ioi 0}
  add_mem' {h k} hh hk := ⟨hh.1.add hk.1, hh.2.1.add hk.2.1,
    (closure_mono (Function.support_add h k)).trans (by
      rw [closure_union]
      exact union_subset hh.2.2 hk.2.2)⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport_zero]⟩
  smul_mem' c h hh := ⟨contDiff_const.smul hh.1, hh.2.1.smul_left (f := fun _ => c),
    (tsupport_smul_subset_right (fun _ => c) h).trans hh.2.2⟩

/-- Test functions vanish outside the half line. -/
theorem halfLineTests_eq_zero (h : halfLineTests) {t : ℝ} (ht : t ≤ 0) : h.1 t = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm => not_lt.2 ht (h.2.2.2 hm)

/-- The derivative of test functions. -/
def halfLineDeriv : halfLineTests →ₗ[ℝ] halfLineTests where
  toFun h := ⟨deriv h.1, (contDiff_infty_iff_deriv.1 h.2.1).2, h.2.2.1.deriv,
    tsupport_deriv_subset.trans h.2.2.2⟩
  map_add' h k := Subtype.ext (funext fun t => deriv_add
    ((h.2.1.differentiable (by simp)) t) ((k.2.1.differentiable (by simp)) t))
  map_smul' c h := Subtype.ext (funext fun t => deriv_const_smul c
    ((h.2.1.differentiable (by simp)) t))

/-- A test function as a square integrable function. -/
def halfLineToLp : halfLineTests →ₗ[ℝ] HalfLineL2 where
  toFun h := (h.2.1.continuous.memLp_of_hasCompactSupport h.2.2.1).toLp h.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coeFn_halfLineToLp (h : halfLineTests) :
    halfLineToLp h =ᵐ[volume.restrict (Ioi (0 : ℝ))] h.1 :=
  (h.2.1.continuous.memLp_of_hasCompactSupport h.2.2.1 :
    MemLp h.1 2 (volume.restrict (Ioi (0 : ℝ)))).coeFn_toLp

/-- The pairing with a test function. -/
theorem inner_halfLineToLp (u : HalfLineL2) (h : halfLineTests) :
    ⟪halfLineToLp h, u⟫ = ∫ t in Ioi 0, h.1 t * u t := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_halfLineToLp h] with t ht
  rw [ht]
  simp [mul_comm]

/-- The pairing of two test functions. -/
theorem inner_halfLineToLp_toLp (h k : halfLineTests) :
    ⟪halfLineToLp h, halfLineToLp k⟫ = ∫ t, h.1 t * k.1 t := by
  rw [inner_halfLineToLp, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))
    (f := fun t => h.1 t * k.1 t)
    fun t ht => by rw [halfLineTests_eq_zero h (not_lt.1 ht), zero_mul]]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_halfLineToLp k] with t ht
  rw [ht]

/-- **Integration by parts.** -/
theorem inner_halfLineDeriv (h k : halfLineTests) :
    ⟪halfLineToLp (halfLineDeriv h), halfLineToLp k⟫ =
      -⟪halfLineToLp h, halfLineToLp (halfLineDeriv k)⟫ := by
  have hint : ∀ h k : halfLineTests, Integrable fun t => h.1 t * k.1 t := fun h k =>
    (h.2.1.continuous.mul k.2.1.continuous).integrable_of_hasCompactSupport h.2.2.1.mul_right
  rw [inner_halfLineToLp_toLp, inner_halfLineToLp_toLp, eq_neg_iff_add_eq_zero,
    ← integral_add (hint _ _) (hint _ _)]
  refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun t => h.1 t * k.1 t) (fun t => ?_)
    ((hint _ _).add (hint _ _)) (hint _ _)
  exact ((h.2.1.differentiable (by simp)) t).hasDerivAt.mul
    ((k.2.1.differentiable (by simp)) t).hasDerivAt

/-- The two shifts of a test function have one norm. -/
theorem norm_halfLineDeriv_sub (μ : ℝ) (h : halfLineTests) :
    ‖halfLineToLp (halfLineDeriv h - μ • h)‖ = ‖halfLineToLp (halfLineDeriv h + μ • h)‖ := by
  have h0 : ⟪halfLineToLp (halfLineDeriv h), halfLineToLp h⟫ = 0 := by
    have h1 := inner_halfLineDeriv h h
    rw [real_inner_comm] at h1 ⊢
    linarith
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), map_sub, map_add, map_smul, norm_sub_sq_real,
    norm_add_sq_real, real_inner_smul_right, h0]
  ring

/-- A test function of integral zero is the derivative of a test function. -/
private theorem exists_halfLineDeriv_eq (g : halfLineTests) (hg : ∫ t, g.1 t = 0) :
    ∃ k, halfLineDeriv k = g := by
  have hc := g.2.1.continuous
  obtain ⟨a, b, ha, hab⟩ : ∃ a b : ℝ, 0 < a ∧ tsupport g.1 ⊆ Icc a b := by
    rcases (tsupport g.1).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, 1, one_pos, by simp [h0]⟩
    · obtain ⟨x, hx, hmin⟩ := g.2.2.1.isCompact.exists_isLeast h0
      obtain ⟨y, hy, hmax⟩ := g.2.2.1.isCompact.exists_isGreatest h0
      exact ⟨x, y, g.2.2.2 hx, fun t ht => ⟨hmin ht, hmax ht⟩⟩
  have hout : ∀ t ∉ Icc a b, g.1 t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h => ht (hab h)
  set G : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g.1 s with hG
  have hderiv : ∀ t, HasDerivAt G (g.1 t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hG0 : ∀ t ∉ Icc a b, G t = 0 := fun t ht => by
    rcases not_and_or.1 ht with h | h
    · refine (intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => ?_).trans (by simp)
      refine hout s fun hs' => h (hs'.1.trans ?_)
      rcases le_total 0 t with h0 | h0
      · rw [uIcc_of_le h0] at hs
        exact hs.2
      · rw [uIcc_of_ge h0] at hs
        linarith [hs.2, hs'.1]
    · refine (intervalIntegral.integral_eq_integral_of_support_subset fun s hs => ?_).trans hg
      have := hab (subset_tsupport _ hs)
      exact ⟨ha.trans_le this.1, this.2.trans (not_le.1 h).le⟩
  have hd : deriv G = g.1 := funext fun t => (hderiv t).deriv
  have hsupp : tsupport G ⊆ Icc a b :=
    closure_minimal (fun t ht => by_contra fun h => ht (hG0 t h)) isClosed_Icc
  exact ⟨⟨G, contDiff_infty_iff_deriv.2 ⟨fun t => (hderiv t).differentiableAt, hd ▸ g.2.1⟩,
    HasCompactSupport.intro isCompact_Icc hG0, fun t ht => ha.trans_le (hsupp ht).1⟩,
    Subtype.ext hd⟩

/-- A square integrable function whose derivative is `μ` times itself, in the weak sense, is a
multiple of the exponential. -/
theorem exists_ae_eq_exp {μ : ℝ} {u : HalfLineL2}
    (hu : ∀ h, ⟪halfLineToLp (halfLineDeriv h + μ • h), u⟫ = 0) :
    ∃ c : ℝ, u =ᵐ[volume.restrict (Ioi 0)] fun t => c * Real.exp (μ * t) := by
  set v : ℝ → ℝ := fun t => Real.exp (-(μ * t)) * u t with hv
  have h1 : ∀ k : halfLineTests, ∫ t in Ioi 0, (halfLineDeriv k).1 t * v t = 0 := fun k => by
    have hexp : ContDiff ℝ ∞ fun t : ℝ => Real.exp (-(μ * t)) := by fun_prop
    have h := hu ⟨fun t => Real.exp (-(μ * t)) * k.1 t, hexp.mul k.2.1, k.2.2.1.mul_left,
      tsupport_mul_subset_right.trans k.2.2.2⟩
    rw [inner_halfLineToLp] at h
    refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans h
    have hd : HasDerivAt (fun t => Real.exp (-(μ * t)) * k.1 t)
        (Real.exp (-(μ * t)) * (-(μ * 1)) * k.1 t + Real.exp (-(μ * t)) * deriv k.1 t) t :=
      (((hasDerivAt_id' t).const_mul μ).neg.exp).mul
        ((k.2.1.differentiable (by simp)) t).hasDerivAt
    show deriv k.1 t * (Real.exp (-(μ * t)) * u t) =
      (deriv (fun t => Real.exp (-(μ * t)) * k.1 t) t + μ * (Real.exp (-(μ * t)) * k.1 t)) * u t
    rw [hd.deriv]
    ring
  have hloc : LocallyIntegrableOn v (Ioi 0) := by
    refine LocallyIntegrableOn.continuousOn_mul ?_ (by fun_prop) isOpen_Ioi.isLocallyClosed
    exact locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp u).locallyIntegrable (by norm_num))
  -- a test function of integral one
  let β : ContDiffBump (2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let ρ : halfLineTests := ⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed, by
    rw [β.tsupport_normed_eq, Real.closedBall_eq_Icc]
    intro t ht
    have : (2 : ℝ) - 1 / 2 ≤ t := ht.1
    show 0 < t
    linarith⟩
  have hρ : ∫ t, ρ.1 t = 1 := β.integral_normed
  have hint : ∀ g : halfLineTests, IntegrableOn (fun t => g.1 t * v t) (Ioi 0) := fun g => by
    have hm : MemLp (fun t => Real.exp (-(μ * t)) * g.1 t) 2 (volume.restrict (Ioi 0)) :=
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-(μ * t))).mul
        g.2.1.continuous).memLp_of_hasCompactSupport g.2.2.1.mul_left
    refine (hm.integrable_mul (Lp.memLp u)).congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.mul_apply, hv]
    ring
  set c := ∫ t in Ioi 0, ρ.1 t * v t with hc
  refine ⟨c, ?_⟩
  have h2 : ∀ᵐ t, t ∈ Ioi (0 : ℝ) → v t - c = 0 := by
    refine isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hloc.sub ((locallyIntegrable_const c).locallyIntegrableOn _)) fun g hg hgc hgs => ?_
    set g' : halfLineTests := ⟨g, hg, hgc, hgs⟩
    have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
    have hρi : Integrable ρ.1 := ρ.2.1.continuous.integrable_of_hasCompactSupport ρ.2.2.1
    obtain ⟨k, hk⟩ := exists_halfLineDeriv_eq (g' - (∫ t, g t) • ρ) (by
      show ∫ t, (g t - (∫ t, g t) * ρ.1 t) = 0
      rw [integral_sub hgi (hρi.const_mul _), integral_const_mul, hρ, mul_one, sub_self])
    have h3 := h1 k
    rw [hk] at h3
    have h4 : ∫ t in Ioi 0, (g t * v t - (∫ t, g t) * (ρ.1 t * v t)) = 0 := by
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t => ?_)) h3
      show _ = (g t - (∫ t, g t) * ρ.1 t) * v t
      ring
    rw [integral_sub (hint g') ((hint ρ).const_mul _), integral_const_mul, ← hc] at h4
    have hg0 : ∀ t ∉ Ioi (0 : ℝ), g t = 0 := fun t ht => halfLineTests_eq_zero g' (not_lt.1 ht)
    have h5 : ∫ t in Ioi 0, g t = ∫ t, g t :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hg0
    have h6 : ∫ t in Ioi 0, g t • (v t - c) =
        (∫ t in Ioi 0, g t * v t) - c * ∫ t in Ioi 0, g t := by
      rw [← integral_const_mul, ← integral_sub (hint g') (hgi.integrableOn.const_mul c)]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [smul_eq_mul]
      ring
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun t ht => by
      rw [hg0 t ht, zero_smul], h6, h5]
    linear_combination h4
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [h2] with t ht ht0
  rw [← sub_eq_zero.1 (ht ht0), hv]
  simp only
  rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- The decaying exponential. -/
theorem memLp_exp {μ : ℝ} (hμ : 0 < μ) :
    MemLp (fun t => Real.exp (-μ * t)) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  refine (integrableOn_exp_mul_Ioi (a := -μ * 2) (by linarith) 0).congr
    (Eventually.of_forall fun t => ?_)
  show Real.exp (-μ * 2 * t) = Real.exp (-μ * t) ^ 2
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The functions `h' + μ h` are dense. -/
theorem denseRange_halfLineStep {μ : ℝ} (hμ : 0 < μ) :
    DenseRange (halfLineToLp ∘ₗ (halfLineDeriv + μ • LinearMap.id)) := by
  rw [DenseRange, ← LinearMap.coe_range, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro u hu
  obtain ⟨c, hc⟩ := exists_ae_eq_exp (μ := μ) (u := u) fun h => hu _ ⟨h, rfl⟩
  have hc0 : c = 0 := by
    have h1 : MemLp (fun _ : ℝ => c) 2 (volume.restrict (Ioi (0 : ℝ))) := by
      refine (Lp.memLp u).mono (by fun_prop) ?_
      filter_upwards [hc, ae_restrict_mem measurableSet_Ioi] with t ht ht0
      rw [ht, norm_mul]
      refine le_mul_of_one_le_right (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact Real.one_le_exp (mul_nonneg hμ.le (le_of_lt ht0))
    have h2 := (memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top).1 h1
    simpa using h2
  refine Lp.ext (hc.trans ?_)
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioi (0 : ℝ)))] with t ht
  rw [ht, hc0, zero_mul, Pi.zero_apply]

/-- **The shift of the half line**: an isometry of `L²(0, ∞)` whose range is the orthogonal
complement of one function `w`, and which turns `p' + μ p` into `p' - μ p` up to a multiple of
`w`. -/
theorem exists_halfLineShift {μ : ℝ} (hμ : 0 < μ) :
    ∃ (T : HalfLineL2 →ₗᵢ[ℝ] HalfLineL2) (w : HalfLineL2), w ≠ 0 ∧
      (∀ y, y ∈ T.toLinearMap.range ↔ ⟪w, y⟫ = 0) ∧
      ∀ f p, (∀ h, ⟪halfLineToLp h, f⟫ = ⟪halfLineToLp (μ • h - halfLineDeriv h), p⟫) →
        ∃ c : ℝ, T f - f + (2 * μ) • p = c • w := by
  set e : halfLineTests →ₗ[ℝ] HalfLineL2 := halfLineToLp ∘ₗ (halfLineDeriv + μ • LinearMap.id)
  set f : halfLineTests →ₗ[ℝ] HalfLineL2 := halfLineToLp ∘ₗ (halfLineDeriv - μ • LinearMap.id)
  have hdense : DenseRange e := denseRange_halfLineStep hμ
  have hnorm : ∀ h, ‖f h‖ = ‖e h‖ := norm_halfLineDeriv_sub μ
  have hle : ∀ h, ‖f h‖ ≤ 1 * ‖e h‖ := fun h => by rw [one_mul, hnorm]
  set T₀ := f.extendOfNorm e
  have hT₀ : ∀ h, T₀ (e h) = f h := LinearMap.extendOfNorm_eq hdense ⟨1, hle⟩
  let T : HalfLineL2 →ₗᵢ[ℝ] HalfLineL2 := ⟨T₀.toLinearMap, fun x =>
    hdense.induction_on (p := fun x => ‖T₀ x‖ = ‖x‖) x (isClosed_eq (by fun_prop) (by fun_prop))
      fun h => by rw [hT₀, hnorm]⟩
  set w : HalfLineL2 := (memLp_exp hμ).toLp _ with hw_def
  have hw : w =ᵐ[volume.restrict (Ioi 0)] fun t => Real.exp (-μ * t) := (memLp_exp hμ).coeFn_toLp
  have hw0 : w ≠ 0 := fun h0 => by
    have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := ae_restrict_neBot.2 (by simp)
    obtain ⟨t, ht, ht'⟩ := (hw.and (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioi (0 : ℝ))))).exists
    rw [h0, ht', Pi.zero_apply] at ht
    exact (Real.exp_pos _).ne ht
  -- the orthogonal complement of the functions `h' - μ h`
  have horth : ∀ u : HalfLineL2, (∀ h, ⟪f h, u⟫ = 0) → ∃ c : ℝ, u = c • w := fun u hu => by
    obtain ⟨c, hc⟩ := exists_ae_eq_exp (μ := -μ) (u := u) fun h => by
      rw [show halfLineDeriv h + (-μ) • h = halfLineDeriv h - μ • h by module]
      exact hu h
    refine ⟨c, Lp.ext (hc.trans ?_)⟩
    filter_upwards [Lp.coeFn_smul c w, hw] with t ht ht'
    rw [ht, Pi.smul_apply, ht', smul_eq_mul]
  have hfw : ∀ h, ⟪f h, w⟫ = 0 := fun h => by
    have hd : ∀ t, HasDerivAt (fun t => h.1 t * Real.exp (-μ * t))
        ((deriv h.1 t - μ * h.1 t) * Real.exp (-μ * t)) t := fun t =>
      (((h.2.1.differentiable (by simp)) t).hasDerivAt.mul
        (((hasDerivAt_id' t).const_mul (-μ)).exp)).congr_deriv (by ring)
    have hc : Continuous fun t => (deriv h.1 t - μ * h.1 t) * Real.exp (-μ * t) :=
      (((halfLineDeriv h).2.1.continuous).sub (continuous_const.mul h.2.1.continuous)).mul
        (by fun_prop)
    have h0 : ∀ t ∉ Ioi (0 : ℝ), (deriv h.1 t - μ * h.1 t) * Real.exp (-μ * t) = 0 := fun t ht => by
      rw [halfLineTests_eq_zero h (not_lt.1 ht),
        show deriv h.1 t = 0 from halfLineTests_eq_zero (halfLineDeriv h) (not_lt.1 ht)]
      ring
    have hI := (setIntegral_eq_integral_of_forall_compl_eq_zero h0).trans
      (integral_eq_zero_of_hasDerivAt_of_integrable hd
        (hc.integrable_of_hasCompactSupport
          (((halfLineDeriv h).2.2.1.sub h.2.2.1.mul_left).mul_right))
        ((h.2.1.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport h.2.2.1.mul_right))
    refine ((inner_halfLineToLp w (halfLineDeriv h - μ • h)).trans (integral_congr_ae ?_)).trans hI
    filter_upwards [hw] with t ht
    rw [ht]
    rfl
  have hTe : ∀ h, T (e h) = f h := hT₀
  refine ⟨T, w, hw0, fun y => ⟨?_, fun hy => ?_⟩, fun g p hgp => ?_⟩
  · rintro ⟨x, rfl⟩
    refine hdense.induction_on (p := fun x => ⟪w, T x⟫ = 0) x
      (isClosed_eq (by fun_prop) continuous_const) fun h => ?_
    rw [hTe, real_inner_comm]
    exact hfw h
  · have hcl : IsClosed (T.toLinearMap.range : Set HalfLineL2) :=
      T.isometry.isClosedEmbedding.isClosed_range
    have : CompleteSpace T.toLinearMap.range := hcl.completeSpace_coe
    rw [← Submodule.orthogonal_orthogonal T.toLinearMap.range]
    intro u hu
    obtain ⟨c, rfl⟩ := horth u fun h => hu _ ⟨e h, hTe h⟩
    rw [real_inner_smul_left, hy, mul_zero]
  · refine horth _ fun h => ?_
    have h1 : ⟪f h, T g⟫ = ⟪e h, g⟫ := by rw [← hTe, T.inner_map_map]
    have h2 := hgp h
    have h3 : f h = halfLineToLp (halfLineDeriv h) - μ • halfLineToLp h := by
      simp [f, map_sub]
    have h4 : e h = halfLineToLp (halfLineDeriv h) + μ • halfLineToLp h := by
      simp [e, map_add]
    rw [inner_add_right, inner_sub_right, h1, h3, h4]
    simp only [map_sub, map_smul, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_right] at h2 ⊢
    linear_combination (2 * μ) * h2

end FurtherProofs.PropertyP
