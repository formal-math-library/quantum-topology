/-
Gauge transformations of fields with limits at the ends of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.BoundedGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FiniteClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.NeckTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Limits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.CountableGauge
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.ConstantPhases

/-!
# Transforms of fields with limits

Gauge transformations of the slices which are exponentials of functions come from gauge
transformations of the four-manifold.  They change the limits of fields.  So countably many
generators suffice as limits.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_countable_isGenerator`: countably many
  generators.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_contMDiff_eq`: functions on the slices as a
  function on the four-manifold.
* `FurtherProofs.MonopoleKnot.SpincBundle.End.exists_pathNormNat_gaugeField_sub_le`: transforms of
  paths with limits.
* `FurtherProofs.MonopoleKnot.SpincBundle.End.IsAsymptotic.gauge`: the limits of transforms.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MonopoleFloer
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- **Countably many generators** on a slice represent all, up to gauge transformations which are
exponentials of functions. -/
theorem SliceDatum.IsRegular.exists_countable_isGenerator {D : SliceDatum} (hD : D.IsRegular) :
    ∃ R : Set (MonopoleFloer.Field D.Slice), R.Countable ∧ (∀ x ∈ R, D.IsGenerator x) ∧
      ∀ x, D.IsGenerator x → ∃ f : D.Slice → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
        gaugeField D.isLocalFrameOn D.field (fun y => Complex.exp (f y * Complex.I)) x ∈ R := by
  have hu0 := D.field_ne_zero
  have := hD.finite_criticalClass
  choose s hs using fun a : D.CriticalClass => a.exists_isRepresentedBy
  obtain ⟨G, hG, hGc, hGe⟩ := exists_countable_gaugeGroup D.Slice
  have hinv {h : D.Slice → ℂ} (hh : h ∈ gaugeGroup D.Slice) (x : MonopoleFloer.Field D.Slice) :
      gaugeField D.isLocalFrameOn D.field (fun y => (h y)⁻¹)
        (gaugeField D.isLocalFrameOn D.field h x) = x := by
    have h1 (y : D.Slice) : h y * (h y)⁻¹ = 1 :=
      mul_inv_cancel₀ (norm_ne_zero_iff.1 ((hh.2 y).trans_ne one_ne_zero))
    rw [gaugeField_gaugeField hu0 (inv_mem_gaugeGroup hh) hh]
    simp only [h1, gaugeField_one]
  refine ⟨image2 (fun h x => gaugeField D.isLocalFrameOn D.field (fun y => (h y)⁻¹) x) G
    (range s), hGc.image2 (countable_range s) _, ?_, fun x hx => ?_⟩
  · rintro _ ⟨h, hh, _, ⟨a, rfl⟩, rfl⟩
    exact (hs a).isGenerator.gaugeField (inv_mem_gaugeGroup (hG hh))
  · obtain ⟨a, ha⟩ := hx.exists_isRepresentedBy
    obtain ⟨g, hg, hgs⟩ := ha.iff.1 (hs a)
    obtain ⟨h, hh, f, hf, hgf⟩ := hGe g hg
    refine ⟨f, hf, h, hh, s a, ⟨a, rfl⟩, ?_⟩
    have h1 := exp_mem_gaugeGroup hf 1
    simp only [one_mul] at h1
    rw [hgs, funext hgf]
    exact (congrArg _ (gaugeField_gaugeField hu0 (hG hh) h1 x).symm).trans (hinv (hG hh) _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {u : M → PairSpace}

/-- **Functions on the slices** far out on the ends of a manifold. -/
theorem SpincBundle.exists_contMDiff_eq {κ : Type*} {τ : M → ℝ} {Φ : κ → S.End}
    (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) {f : ∀ k, (Φ k).datum.Slice → ℝ}
    (hf : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f k)) : ∃ ξ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ξ ∧
      ∀ k t y, 1 ≤ (Φ k).sign * t → ξ ((Φ k).map (t, y)) = f k y := by
  obtain ⟨v, hv⟩ := h.exists_map_eq_apply fun k p => f k p.2
  refine ⟨fun x => Real.smoothTransition (2 * τ x - 1) * v x, fun x => ?_, fun k t y ht => ?_⟩
  · rcases lt_or_ge (τ x) (1 / 2) with hx | hx
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt h.contMDiff.continuous continuous_const).mem_nhds hx]
        with y (hy : τ y < 1 / 2)
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (x := x) (lt_of_lt_of_le (by norm_num) hx)
      refine ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
        contDiff_const)).contMDiff.comp h.contMDiff _).mul (MetricBundle.isSmoothAt_trivial.1
          (((Φ k).toMetricEnd.isIdentification.trivial.isSmoothAt_comp_iff hp).1
            (MetricBundle.isSmoothAt_trivial.2
              ((((hf k).comp contMDiff_snd) p).congr_of_eventuallyEq ?_))))
      filter_upwards [(Φ k).toMetricEnd.map.open_source.mem_nhds hp] with q hq using hv k q hq
  · have hp := ((Φ k).toMetricEnd.mem_source_map (t, y)).2 (one_pos.trans_le ht)
    have h1 : τ ((Φ k).map (t, y)) = (Φ k).sign * t := h.apply_map k _ hp
    refine Eq.trans ?_ (hv k _ hp)
    show Real.smoothTransition (2 * τ ((Φ k).map (t, y)) - 1) * _ = _
    rw [h1, Real.smoothTransition.one_of_one_le
        (le_sub_iff_add_le.2 ((add_le_add ht ht).trans_eq (two_mul _).symm)), one_mul]
    rfl

/-- **Transforms of paths of slices** tend to the transform of the limit as fast as the paths to the
limit. -/
theorem SpincBundle.End.exists_pathNormNat_gaugeField_sub_le {e : S.End} (hu : S.pairs.IsSmooth u)
    {x : MonopoleFloer.Field e.datum.Slice} (hx : IsSmoothField x) {k : e.datum.Slice → ℂ}
    (hk : k ∈ gaugeGroup e.datum.Slice) (m : ℕ) :
    ∃ D, ∀ w : ℝ → MonopoleFloer.Field e.datum.Slice, (∀ t, 1 < e.sign * t →
      w t = gaugeField e.datum.isLocalFrameOn e.datum.field k (e.slice u t)) → ∀ s > 1,
        pathNormNat e.datum.frame m (fun t => w (e.sign * (s + t)) -
          gaugeField e.datum.isLocalFrameOn e.datum.field k x) ≤
            D * pathNormNat e.datum.frame m fun t => e.slice u (e.sign * (s + t)) - x := by
  obtain ⟨c, z, hz, hcz⟩ := e.exists_contMDiff_path hu
  have hzs : IsSmoothFamily z := ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hz,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff hz⟩
  obtain ⟨D, hD⟩ := exists_pathNormNat_turnField_le (he := e.datum.isLocalFrameOn)
    e.datum.contMDiff_field e.datum.field_ne_zero m
      (fieldNorm e.datum.frame m (gaugeField e.datum.isLocalFrameOn e.datum.field k 0))
  refine ⟨D, fun w hw s hs1 => ?_⟩
  have hes (q : ℝ) : e.sign * (e.sign * q) = q := by rw [← mul_assoc, e.sign_mul_self, one_mul]
  have h1 : IsSmoothFamily fun q => z (e.sign * (s + q)) - x := by
    have h2 := isSmoothFamily_comp hzs (contDiff_const.mul (contDiff_const.add contDiff_id) :
      ContDiff ℝ ∞ fun q : ℝ => e.sign * (s + q))
    exact ⟨h2.1.sub (hx.1.comp contMDiff_snd), h2.2.sub (hx.2.comp contMDiff_snd)⟩
  have h2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∀ᶠ q in 𝓝 t, 1 < e.sign * (e.sign * (s + q)) := by
    filter_upwards [lt_mem_nhds (show 1 - s < t from sub_lt_iff_lt_add.2
        (lt_add_of_nonneg_of_lt ht.1 hs1))] with q hq
    rw [hes]
    exact sub_lt_iff_lt_add'.1 hq
  have h3 : pathNormNat e.datum.frame m (fun q => z (e.sign * (s + q)) - x) =
      pathNormNat e.datum.frame m fun q => e.slice u (e.sign * (s + q)) - x :=
    pathNormNat_congr m fun t ht => (h2 t ht).mono fun q hq => by
      simp only [(hcz _ hq.le).2]
  have h4 := hD k hk 0 ⟨contMDiff_const, contMDiff_const⟩
    ((fieldNorm_zero_right m).trans_le (Real.sqrt_nonneg _)) le_rfl _ h1
  refine (pathNormNat_congr m fun t ht => (h2 t ht).mono fun q hq => ?_).trans_le
    (h4.trans_eq (congrArg (D * ·) h3))
  have h5 := gaugeField_add_smul (he := e.datum.isLocalFrameOn) (u := e.datum.field) (g := k) x
    (e.slice u (e.sign * (s + q)) - x) 1
  rw [one_smul, one_smul, add_sub_cancel] at h5
  simp only [hw _ hq, (hcz _ hq.le).2, h5, add_sub_cancel_left]

/-- **Transforms of fields with limits** by gauge transformations which do not depend on the time
far out. -/
theorem SpincBundle.End.IsAsymptotic.gauge {e : S.End} {x : MonopoleFloer.Field e.datum.Slice}
    {r δ : ℝ} (h : e.IsAsymptotic u x r δ) (hu : S.pairs.IsSmooth u) (hx : IsSmoothField x)
    {g : M → ℂ} (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) {k : e.datum.Slice → ℂ}
    (hk : k ∈ gaugeGroup e.datum.Slice)
    (hgk : ∀ t y, 1 ≤ e.sign * t → g (e.map (t, y)) = k y) :
    e.IsAsymptotic (gauge T g u) (gaugeField e.datum.isLocalFrameOn e.datum.field k x)
      (max r 1) δ := by
  refine ⟨fun t ht => funext fun y => ?_, fun m => ?_⟩
  · obtain ⟨htr, ht1⟩ := max_lt_iff.1 ht
    have hp : (t, y) ∈ e.map.source := (e.toMetricEnd.mem_source_map _).2 (one_pos.trans ht1)
    have h1 : g ∘ e.map =ᶠ[𝓝 (t, y)] fun q => k q.2 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds
        (show 1 < e.sign * (t, y).1 from ht1)] with q (hq : 1 < e.sign * q.1)
      exact hgk q.1 q.2 hq.le
    have h2 : frameDeriv T.frame 0 g (e.map (t, y)) = 0 := by
      rw [← e.isIdentification_plus.toIsIdentification.frameDeriv_comp hp 0
        (hg.mdifferentiableAt (by simp)), frameDeriv, h1.mfderiv_eq]
      exact frameDeriv_cylinderFrame_zero_comp_snd (e := e.datum.metric.frame) (p := (t, y))
        (hk.1.mdifferentiableAt (by simp))
    have h3 (w : M → PairSpace) : e.time w t y = (w (e.map (t, y))).fst 0 :=
      congrArg (fun q : PairSpace => q.fst 0) (e.toPath_time_slice w (t, y))
    have h4 : e.time (MonopoleKnot.gauge T g u) t y =
        (u (e.map (t, y))).fst 0 - ((g (e.map (t, y)))⁻¹ * frameDeriv T.frame 0 g
          (e.map (t, y))).im := h3 _
    rw [h4, h2, ← h3, h.time_eq_zero t htr]
    simp
  · obtain ⟨C, hC⟩ := h.pathNorm_le m
    obtain ⟨D, hD⟩ := e.exists_pathNormNat_gaugeField_sub_le hu hx hk m
    refine ⟨|D| * C, fun s hsr => ?_⟩
    obtain ⟨hsr, hs1⟩ := max_lt_iff.1 hsr
    refine (hD _ (fun t ht => (e.slice_gauge hg ((e.mem_times t).2 (one_pos.trans ht))).trans
      (congrArg (gaugeField _ _ · _) (funext fun y => hgk t y ht.le))) s hs1).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self D) (hC s hsr) (Real.sqrt_nonneg _) (abs_nonneg D)

end FurtherProofs.MonopoleKnot
