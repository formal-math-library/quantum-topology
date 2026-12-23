/-
The charge of a part of a four-manifold with ends as a boundary term.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Transgression
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Integral
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Algebra
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Slice
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Exhaustion

/-!
# The charge as a boundary term

The charge of a connection on the determinant line of a spin-c structure does not change if the
connection changes in a compact set.  So the charge of a compact part of a four-manifold with ends
is a constant plus the Chern-Simons functionals of the slices at its boundary.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.integral_chargeDensity_sub_eq_zero`: changes in compact
  sets.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_integral_chargeDensity_eq`: the charge and the
  functionals of the slices.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The derivative of a cut-off function. -/
theorem deriv_cutoff_eq_zero {η : ℝ → ℝ} {δ R : ℝ} (h1 : ∀ s ≤ δ, η s = 1)
    (h0 : ∀ s, R ≤ s → η s = 0) {s : ℝ} (hs : s ∉ Icc δ R) : deriv η s = 0 := by
  rcases lt_or_ge s δ with hs' | hs'
  · have h : η =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds hs'] with r hr using h1 r (le_of_lt hr)
    rw [h.deriv_eq, deriv_const]
  · have h : η =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds (not_le.1 fun h => hs ⟨hs', h⟩)] with r hr using
        h0 r (le_of_lt hr)
    rw [h.deriv_eq, deriv_const]

/-- The product of a function with compact support and one which is continuous there. -/
theorem integrable_mul_of_notMem_Icc {g F : ℝ → ℝ} {δ R : ℝ} (hg : Continuous g)
    (h0 : ∀ s ∉ Icc δ R, g s = 0) (hF : ∀ s ∈ Icc δ R, ContinuousAt F s) :
    Integrable fun s => g s * F s := by
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun s => ?_)
    (HasCompactSupport.intro isCompact_Icc fun s hs => by rw [h0 s hs, zero_mul])
  by_cases hs : s ∈ Icc δ R
  · exact hg.continuousAt.mul (hF s hs)
  · refine continuousAt_const (y := (0 : ℝ)) |>.congr ?_
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs] with r hr
    rw [h0 r hr, zero_mul]

namespace SpincBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {a b : M → PiLp 2 fun _ : Fin 4 => ℝ} {v w : M → PairSpace}

private theorem inner_smul_I (c d : ℝ) :
    ⟪c • (Complex.I : ℍ[ℝ]), d • (Complex.I : ℍ[ℝ])⟫ = c * d := by
  have h : ⟪(Complex.I : ℍ[ℝ]), Complex.I⟫ = 1 := by
    rw [Quaternion.inner_def]
    simp
  rw [real_inner_smul_left, real_inner_smul_right, h, mul_one]

/-- The charge is that of the connection of the algebra. -/
theorem chargeDensity_lineForm (ha : (MetricBundle.trivial T ℝ).forms.IsSmooth a) (x : M) :
    S.algebra.chargeDensity (lineForm a) x = S.chargeDensity a x := by
  simp only [QuaternionBundle.chargeDensity, S.curvature_lineForm ha, inner_smul_I, neg_mul_neg,
    chargeDensity]

/-- The energy is that of the connection of the algebra. -/
theorem energyDensity_lineForm (ha : (MetricBundle.trivial T ℝ).forms.IsSmooth a) (x : M) :
    S.algebra.energyDensity (lineForm a) x = S.energyDensity a x := by
  have h (c : ℝ) : ‖c • (Complex.I : ℍ[ℝ])‖ ^ 2 = c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_smul_I, sq]
  simp only [QuaternionBundle.energyDensity, S.curvature_lineForm ha, h, neg_sq, energyDensity]

/-- The density of the energy is continuous. -/
theorem continuous_energyDensity (ha : (MetricBundle.trivial T ℝ).forms.IsSmooth a) :
    Continuous (S.energyDensity a) :=
  (funext (energyDensity_lineForm (S := S) ha) : _ = S.energyDensity a) ▸
    QuaternionBundle.continuous_energyDensity (S.isConnection_lineForm ha)

/-- The density of the charge is continuous. -/
theorem continuous_chargeDensity (ha : (MetricBundle.trivial T ℝ).forms.IsSmooth a) :
    Continuous (S.chargeDensity a) :=
  (funext (chargeDensity_lineForm (S := S) ha) : _ = S.chargeDensity a) ▸
    QuaternionBundle.continuous_chargeDensity (S.isConnection_lineForm ha)

omit [BoundarylessManifold I M] in
/-- The density of the charge depends on the connection near the point. -/
private theorem chargeDensity_congr {x : M} (h : a =ᶠ[𝓝 x] b) :
    S.chargeDensity a x = S.chargeDensity b x := by
  simp only [chargeDensity, curvature_congr h]

omit [BoundarylessManifold I M] in
/-- Fields which agree on a slice. -/
theorem Neck.slice_congr (N : S.Neck) {t : ℝ} (h : ∀ y, v (N.map (t, y)) = w (N.map (t, y))) :
    N.slice v t = N.slice w t := by
  classical
  set c := Function.update (N.time w) t (N.time v t)
  set z := Function.update (N.slice w) t (N.slice v t) with hz
  have h1 : N.datum.pathEquiv (c, z) = N.datum.pathEquiv (N.time w, N.slice w) := by
    funext p
    have h2 (u : M → PairSpace) (hc : c p.1 = N.time u p.1) (hz : z p.1 = N.slice u p.1) :
        N.datum.pathEquiv (c, z) p = u (N.map p) := by
      refine Eq.trans ?_ (N.toPath_time_slice u p)
      show toPath _ _ _ c z p = _
      simp only [toPath, hc, hz]
    refine Eq.trans ?_ (N.toPath_time_slice w p).symm
    rcases eq_or_ne p.1 t with hp | hp
    · obtain ⟨s, y⟩ := p
      subst hp
      exact (h2 v (Function.update_self _ _ _) (Function.update_self _ _ _)).trans (h y)
    · exact h2 w (Function.update_of_ne hp _ _) (Function.update_of_ne hp _ _)
  have h2 : z = N.slice w := congrArg Prod.snd (N.datum.pathEquiv.injective h1)
  rw [← h2, hz, Function.update_self]

/-- The Chern-Simons functional of the slices of an end. -/
theorem End.hasDerivAt_chernSimonsDirac (e : S.End) (hv : S.pairs.IsSmooth v) {s : ℝ}
    (hs : 0 < s) : HasDerivAt (fun s => chernSimonsDirac e.datum.isLocalFrameOn e.datum.field
      ((e.slice v (e.sign * s)).1, 0)) (-(e.sign * ∫ y, S.chargeDensity
      (fun x => (v x).fst) (e.map (e.sign * s, y)) ∂frameVolume e.datum.frame)) s := by
  have ht : e.sign * s ∈ e.times := by
    rwa [e.mem_times, ← mul_assoc, e.sign_mul_self, one_mul]
  have h := (e.toNeck.hasDerivAt_chernSimonsDirac hv ht).comp s
    ((hasDerivAt_id s).const_mul e.sign)
  refine h.congr_deriv ?_
  ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] [T2Space M]

/-- **A change of the connection in a compact set** does not change the charge. -/
theorem integral_chargeDensity_sub_eq_zero (ha : (MetricBundle.trivial T ℝ).forms.IsSmooth a)
    (hb : (MetricBundle.trivial T ℝ).forms.IsSmooth b) (h : HasCompactSupport fun x => b x - a x) :
    Integrable (fun x => S.chargeDensity b x - S.chargeDensity a x) T.volume ∧
      ∫ x, (S.chargeDensity b x - S.chargeDensity a x) ∂T.volume = 0 := by
  have h1 := S.algebra.integral_chargeDensity_sub_eq_zero (S.isConnection_lineForm ha)
    (S.isConnection_lineForm hb) (h.mono' fun x hx => ?_)
  · simpa only [chargeDensity_lineForm ha, chargeDensity_lineForm hb] using h1
  · refine subset_tsupport _ fun h2 => hx ?_
    have h3 : b x = a x := sub_eq_zero.1 h2
    simp [lineForm, h3]

section Ends

variable {κ : Type*} [Fintype κ] {Φ : κ → S.End} {τ : M → ℝ}
  (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) {δ R : ℝ}
  (hδ : 0 < δ) (h1 : ∀ s ≤ δ, η s = 1) (h0 : ∀ s, R ≤ s → η s = 0)

/-- The Chern-Simons functional of a slice of an end. -/
private def endFunctional (e : S.End) (v : M → PairSpace) (s : ℝ) : ℝ :=
  chernSimonsDirac e.datum.isLocalFrameOn e.datum.field ((e.slice v (e.sign * s)).1, 0)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [T2Space M] in
include hη hδ h1 h0 in
private theorem integrable_deriv_mul_endFunctional (e : S.End) (hv : S.pairs.IsSmooth v) :
    Integrable fun s => deriv η s * endFunctional e v s :=
  integrable_mul_of_notMem_Icc (hη.continuous_deriv (by simp))
    (fun _ hs => deriv_cutoff_eq_zero h1 h0 hs) fun _ hs =>
      (e.hasDerivAt_chernSimonsDirac hv (hδ.trans_le hs.1)).continuousAt

omit [SigmaCompactSpace M] [T2Space M] [Fintype κ] in
include h hη hδ h1 h0 in
/-- Connections which vanish far out. -/
private theorem integral_charge_end (hv : S.pairs.IsSmooth v) {R' : ℝ}
    (hR : ∀ x, R' ≤ τ x → v x = 0) {f : M → ℝ} (hf : Integrable f T.volume)
    (hfv : ∀ x, f x = (η (τ x) - 1) * (S.chargeDensity (fun x => (v x).fst) x -
      S.chargeDensity (fun x => ((0 : M → PairSpace) x).fst) x)) (k : κ) :
    ∫ s in Ioi 0, ∫ y, f ((Φ k).map ((Φ k).sign * s, y)) ∂frameVolume (Φ k).datum.frame =
      (Φ k).sign * ∫ s, deriv η s * (endFunctional (Φ k) v s - endFunctional (Φ k) 0 s) := by
  set e := Φ k
  have hz : S.pairs.IsSmooth 0 := MetricBundle.isSmooth_zero
  set J : ℝ → ℝ := fun s => ∫ y, f (e.map (e.sign * s, y)) ∂frameVolume e.datum.frame
  set G : ℝ → ℝ := fun s => endFunctional e v s - endFunctional e 0 s
  have hmem {s : ℝ} (hs : 0 < s) (y : e.datum.Slice) : (e.sign * s, y) ∈ e.map.source := by
    rw [e.source_map]
    exact ⟨(e.mem_times _).2 (by rwa [← mul_assoc, e.sign_mul_self, one_mul]), trivial⟩
  have hτ {s : ℝ} (hs : 0 < s) (y : e.datum.Slice) : τ (e.map (e.sign * s, y)) = s := by
    have h2 : τ (e.map (e.sign * s, y)) = e.sign * (e.sign * s) := h.apply_map k _ (hmem hs y)
    rw [h2, ← mul_assoc, e.sign_mul_self, one_mul]
  have hJ := (e.setIntegral_target hf).1
  -- the derivative of the difference of the functionals
  have hG {s : ℝ} (hs : 0 < s) : HasDerivAt (fun s => (η s - 1) * G s)
      (deriv η s * G s - e.sign * J s) s := by
    have hL {u : M → PairSpace} (hu : S.pairs.IsSmooth u) : HasDerivAt (endFunctional e u) _ s :=
      e.hasDerivAt_chernSimonsDirac hu hs
    have h2 := ((hη.differentiable (by simp) s).hasDerivAt.sub_const 1).mul ((hL hv).sub (hL hz))
    refine h2.congr_deriv ?_
    have h3 {a : M → PiLp 2 fun _ : Fin 4 => ℝ} (ha : (MetricBundle.trivial T ℝ).forms.IsSmooth a) :
        Integrable (fun y => S.chargeDensity a (e.map (e.sign * s, y)))
          (frameVolume e.datum.frame) :=
      integrable_frameVolume e.datum.isLocalFrameOn ((continuous_chargeDensity ha).comp
        (e.map.continuousOn.comp_continuous (Continuous.prodMk_right _) (hmem hs)))
    have h4 : J s = (η s - 1) * (∫ y, S.chargeDensity (fun x => (v x).fst) (e.map (e.sign * s, y))
        ∂frameVolume e.datum.frame - ∫ y, S.chargeDensity (fun x => ((0 : M → PairSpace) x).fst)
          (e.map (e.sign * s, y)) ∂frameVolume e.datum.frame) := by
      rw [← integral_sub (h3 (MetricBundle.isSmooth_prod.1 hv).1)
        (h3 (MetricBundle.isSmooth_prod.1 hz).1), ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y => by simp only [hfv, hτ hs])
    rw [h4, Pi.sub_apply]
    ring
  have hK (s : ℝ) : HasDerivAt (fun s => (η s - 1) * G s)
      (deriv η s * G s - e.sign * (Ioi 0).indicator J s) s := by
    rcases lt_or_ge 0 s with hs | hs
    · rw [indicator_of_mem (show s ∈ Ioi 0 from hs)]
      exact hG hs
    · have h3 : η =ᶠ[𝓝 s] fun _ => 1 := by
        filter_upwards [Iio_mem_nhds (hs.trans_lt hδ)] with r hr using h1 r (le_of_lt hr)
      rw [indicator_of_notMem (show s ∉ Ioi 0 from not_lt.2 hs), h3.deriv_eq, deriv_const, zero_mul,
        mul_zero, sub_zero]
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [h3] with r hr
      rw [hr, sub_self, zero_mul]
  have hi1 : Integrable fun s => deriv η s * G s := by
    simp only [G, mul_sub]
    exact (integrable_deriv_mul_endFunctional hη hδ h1 h0 e hv).sub
      (integrable_deriv_mul_endFunctional hη hδ h1 h0 e hz)
  have hi2 : Integrable fun s => e.sign * (Ioi 0).indicator J s :=
    ((integrable_indicator_iff measurableSet_Ioi).2 hJ).const_mul _
  have hb : Tendsto (fun s => (η s - 1) * G s) atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot δ] with s hs
    rw [h1 s hs, sub_self, zero_mul]
  have ht : Tendsto (fun s => (η s - 1) * G s) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop R', eventually_gt_atTop 0] with s hs hs0
    have h2 : e.slice v (e.sign * s) = e.slice 0 (e.sign * s) :=
      e.toNeck.slice_congr fun y => hR _ (by rwa [hτ hs0])
    simp only [G, endFunctional, h2, sub_self, mul_zero]
  have h2 := integral_of_hasDerivAt_of_tendsto hK (hi1.sub hi2) hb ht
  rw [integral_sub hi1 hi2, integral_const_mul, integral_indicator measurableSet_Ioi, sub_zero,
    sub_eq_zero] at h2
  rw [h2, ← mul_assoc, e.sign_mul_self, one_mul]

include h hη hδ h1 h0 in
/-- **The charge as a boundary term.**  The charge of the part of the four-manifold inside is a
constant plus the Chern-Simons functionals of the slices at its boundary. -/
theorem exists_integral_chargeDensity_eq : ∃ c, ∀ v, S.pairs.IsSmooth v →
    ∫ x, η (τ x) * S.chargeDensity (fun x => (v x).fst) x ∂T.volume =
      c + ∑ k, (Φ k).sign * ∫ s, deriv η s * chernSimonsDirac (Φ k).datum.isLocalFrameOn
        (Φ k).datum.field (((Φ k).slice v ((Φ k).sign * s)).1, 0) := by
  have hz : S.pairs.IsSmooth 0 := MetricBundle.isSmooth_zero
  set D : (M → PairSpace) → M → ℝ := fun v => S.chargeDensity fun x => (v x).fst
  have hD {v : M → PairSpace} (hv : S.pairs.IsSmooth v) : Continuous (D v) :=
    continuous_chargeDensity (MetricBundle.isSmooth_prod.1 hv).1
  have hητ : Continuous fun x => η (τ x) := hη.continuous.comp h.contMDiff.continuous
  have hi {v : M → PairSpace} (hv : S.pairs.IsSmooth v) :
      Integrable (fun x => η (τ x) * D v x) T.volume := by
    refine (hητ.mul (hD hv)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (h.isCompact_le R) fun x hx => ?_)
    rw [Pi.mul_apply, h0 _ (not_le.1 hx).le, zero_mul]
  refine ⟨∫ x, η (τ x) * D 0 x ∂T.volume -
    ∑ k, (Φ k).sign * ∫ s, deriv η s * endFunctional (Φ k) 0 s, fun v hv => ?_⟩
  -- the field, cut off far out
  set ρ := PropertyP.stepCutoff (R + 1)
  set w : M → PairSpace := fun x => ρ (τ x) • v x
  have hw : S.pairs.IsSmooth w :=
    hv.smul ((PropertyP.contDiff_stepCutoff _).contMDiff.comp h.contMDiff)
  have hwv {x : M} (hx : τ x ≤ R + 1) : w x = v x := by
    simp only [w, ρ, PropertyP.stepCutoff_eq_one hx, one_smul]
  have h2 : ∫ x, η (τ x) * D v x ∂T.volume = ∫ x, η (τ x) * D w x ∂T.volume := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    rcases lt_or_ge (τ x) (R + 1) with hx | hx
    · refine congrArg (η (τ x) * ·) (chargeDensity_congr ?_)
      filter_upwards [(isOpen_Iio.preimage h.contMDiff.continuous).mem_nhds hx] with y hy
      rw [hwv (le_of_lt hy)]
    · simp only [h0 _ (by linarith), zero_mul]
  have h3 (k : κ) : ∫ s, deriv η s * endFunctional (Φ k) v s =
      ∫ s, deriv η s * endFunctional (Φ k) w s := by
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    by_cases hs : s ∈ Icc δ R
    · have h3 : (Φ k).slice v ((Φ k).sign * s) = (Φ k).slice w ((Φ k).sign * s) := by
        refine (Φ k).toNeck.slice_congr fun y => (hwv ?_).symm
        have hy : ((Φ k).sign * s, y) ∈ (Φ k).map.source := (Φ k).source_map ▸
          ⟨((Φ k).mem_times _).2 (by
            rw [← mul_assoc, (Φ k).sign_mul_self, one_mul]; exact hδ.trans_le hs.1), trivial⟩
        have h4 : τ ((Φ k).map ((Φ k).sign * s, y)) = (Φ k).sign * ((Φ k).sign * s) :=
          h.apply_map k _ hy
        rw [h4, ← mul_assoc, (Φ k).sign_mul_self, one_mul]
        linarith [hs.2]
      simp only [endFunctional, h3]
    · simp only [deriv_cutoff_eq_zero h1 h0 hs, zero_mul]
  have hR (x : M) (hx : R + 1 + 1 ≤ τ x) : w x = 0 := by
    simp only [w, ρ, PropertyP.stepCutoff_eq_zero hx, zero_smul]
  obtain ⟨h4, h5⟩ := integral_chargeDensity_sub_eq_zero (S := S) (MetricBundle.isSmooth_prod.1 hz).1
    (MetricBundle.isSmooth_prod.1 hw).1 (HasCompactSupport.intro (h.isCompact_le (R + 1 + 1))
      fun x hx => by rw [hR x (not_le.1 hx).le]; simp)
  set f : M → ℝ := fun x => (η (τ x) - 1) * (D w x - D 0 x)
  have hf : f = fun x => η (τ x) * D w x - η (τ x) * D 0 x - (D w x - D 0 x) := by
    funext x
    simp only [f]
    ring
  have hfi : Integrable f T.volume := hf ▸ ((hi hw).sub (hi hz)).sub h4
  have h6 : ∫ x, f x ∂T.volume =
      ∫ x, η (τ x) * D w x ∂T.volume - ∫ x, η (τ x) * D 0 x ∂T.volume := by
    refine (congrArg (fun f : M → ℝ => ∫ x, f x ∂T.volume) hf).trans
      ((integral_sub ((hi hw).sub (hi hz)) h4).trans ?_)
    rw [h5, sub_zero]
    exact integral_sub (hi hw) (hi hz)
  have h7 : ∫ x, f x ∂T.volume = ∫ x in {x | 0 < τ x}, f x ∂T.volume :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp only [f, h1 _ ((not_lt.1 hx).trans hδ.le), sub_self, zero_mul]).symm
  have h8 (k : κ) := integral_charge_end h hη hδ h1 h0 hw hR hfi (fun x => rfl) k
  have h9 (k : κ) : ∫ s, deriv η s * (endFunctional (Φ k) w s - endFunctional (Φ k) 0 s) =
      (∫ s, deriv η s * endFunctional (Φ k) w s) - ∫ s, deriv η s * endFunctional (Φ k) 0 s := by
    simp only [mul_sub]
    exact integral_sub (integrable_deriv_mul_endFunctional hη hδ h1 h0 _ hw)
      (integrable_deriv_mul_endFunctional hη hδ h1 h0 _ hz)
  have h10 : ∫ x, f x ∂T.volume =
      (∑ k, (Φ k).sign * ∫ s, deriv η s * endFunctional (Φ k) v s) -
        ∑ k, (Φ k).sign * ∫ s, deriv η s * endFunctional (Φ k) 0 s := by
    rw [h7, setIntegral_ends h hfi, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [h8, h9, h3, mul_sub]
  show ∫ x, η (τ x) * D v x ∂T.volume = _ +
    ∑ k, (Φ k).sign * ∫ s, deriv η s * endFunctional (Φ k) v s
  linarith

end Ends

end SpincBundle

end FurtherProofs.MonopoleKnot
