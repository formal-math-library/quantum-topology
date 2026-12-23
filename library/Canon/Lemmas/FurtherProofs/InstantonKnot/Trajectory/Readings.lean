/-
Bounds of sections of a cylinder in charts.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ReadingPath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TimeIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Dirac
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.FormOrder

/-!
# Bounds in charts

Let the covariant derivatives of a section of a cylinder over a closed manifold be bounded by
multiples of a weight of the time.  Then the same is true for the derivatives of its readings in the
charts of the slice.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.isReadingPath_of_orderSize_le`.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Each point of an open set has a neighbourhood which is fixed by a smooth map of the space to
the set. -/
private theorem exists_contDiff_mapsTo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ∃ h : E → E, ContDiff ℝ ∞ h ∧ (∀ y, h y ∈ U) ∧ ∀ᶠ y in 𝓝 x, h y = y := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  let χ : ContDiffBump x := ⟨r / 3, r / 2, by positivity, by linarith⟩
  refine ⟨fun y => x + χ y • (y - x), contDiff_const.add (χ.contDiff.smul
    (contDiff_id.sub contDiff_const)), fun y => hrU ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg χ.nonneg]
    rcases lt_or_ge (dist y x) (r / 2) with h | h
    · rw [← dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg χ.le_one).trans_lt (h.trans (half_lt_self hr))
    · rw [χ.zero_of_le_dist h, zero_mul]
      exact hr
  · filter_upwards [χ.eventuallyEq_one] with y hy
    rw [hy, Pi.one_apply, one_smul, add_sub_cancel]

namespace MetricBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {w : ℝ → ℝ} {u : ℝ × N → V}

/-- **Bounds in a gauge**, in coordinates of the slice. -/
theorem isWeightedOn_read_comp (hw : ∀ t, 0 ≤ w t) (hu : F.cylinder.IsSmooth u)
    (h : ∀ m, ∃ C : ℝ≥0, ∀ p, F.cylinder.orderSize m u p ≤ C * ENNReal.ofReal (w p.1))
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {U : Set E'}
    (hU : IsOpen U) {φ : E' → N} (hφ : ContMDiffOn 𝓘(ℝ, E') I ∞ φ U) {k : T.Index}
    (hk : MapsTo φ U (T.source k)) :
    IsWeightedOn w U fun z => F.turn k (φ z.2) (u (z.1, φ z.2)) := by
  refine .of_forall_exists hw fun x hx => ?_
  obtain ⟨j, hj, hjU, hjx⟩ := exists_contDiff_mapsTo hU hx
  obtain ⟨O, hjO, hO, hxO⟩ := eventually_nhds_iff.1 hjx
  set θ : ℝ × E' → ℝ × N := fun z => (z.1, φ (j z.2))
  have hθ : ContMDiff 𝓘(ℝ, ℝ × E') (𝓘(ℝ, ℝ).prod I) ∞ θ :=
    contDiff_fst.contMDiff.prodMk fun z => ((hφ.contMDiffAt (hU.mem_nhds (hjU z.2))).comp z
      (hj.comp contDiff_snd).contMDiff.contMDiffAt)
  have hθk (z : ℝ × E') : θ z ∈ T.cylinder.source k := hk (hjU z.2)
  set f : ℝ × E' → V := fun z => F.cylinder.read k u (θ z)
  have hf : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.1 fun z =>
    (hu.contMDiffAt (hθk z)).comp z hθ.contMDiffAt
  have hfg (z : ℝ × E') (hz : z.2 ∈ O) : (fun z : ℝ × E' => F.turn k (φ z.2) (u (z.1, φ z.2)))
      =ᶠ[𝓝 z] f := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hO.mem_nhds hz)] with y hy
    show _ = F.turn k (φ (j y.2)) (u (y.1, φ (j y.2)))
    rw [hjO y.2 hy]
  refine ⟨O, hO, hxO, fun z hz => ((hf.contDiffAt.congr_of_eventuallyEq
    (hfg z hz.2)).contDiffWithinAt), fun K hK hKO m => ⟨fun i hi => ?_⟩⟩
  obtain ⟨C, hC⟩ := exists_enorm_iteratedFDeriv_read_comp_le (T := T.cylinder) (k := k) F.cylinder
    hθ (isCompact_singleton.prod hK : IsCompact ({0} ×ˢ K : Set (ℝ × E'))) (fun z _ => hθk z) m
  obtain ⟨D, hD⟩ := h m
  refine ⟨((C * D : ℝ≥0) : ℝ), fun z hz => ?_⟩
  have h1 := hC _ (hu.comp_add z.1) (0, z.2) ⟨rfl, hz.2⟩ i hi
  have h2 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) i (z.1, 0) (0, z.2)
  have h3 : (fun y : ℝ × E' => F.cylinder.read k (fun p => u (p.1 + z.1, p.2)) (θ y)) =
      fun y => f (y + (z.1, 0)) := funext fun y => by
    show F.turn k (φ (j y.2)) (u (y.1 + z.1, φ (j y.2))) =
      F.turn k (φ (j (y.2 + 0))) (u (y.1 + z.1, φ (j (y.2 + 0))))
    rw [add_zero]
  rw [h3, h2, orderSize_comp_add hu, Prod.mk_add_mk, zero_add, add_zero] at h1
  have h4 := h1.trans (mul_le_mul' le_rfl (hD _))
  rw [((hfg z (hKO hz.2)).iteratedFDeriv ℝ i).eq_of_nhds, ← ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (C * D).coe_nonneg (hw z.1)), ENNReal.ofReal_mul (C * D).coe_nonneg,
    ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul, mul_assoc, ofReal_norm]
  exact h4

variable [MeasurableSpace E] [BorelSpace E] [CompactSpace N] [T2Space N] [I.Boundaryless]

/-- **Bounds in charts** follow from bounds of the covariant derivatives. -/
theorem isReadingPath_of_orderSize_le (hw : ∀ t, 0 ≤ w t) (hu : F.cylinder.IsSmooth u)
    (h : ∀ m, ∃ C : ℝ≥0, ∀ p, F.cylinder.orderSize m u p ≤ C * ENNReal.ofReal (w p.1)) :
    IsReadingPath F.readings w hu.path := fun c =>
  isWeightedOn_read_comp (k := T.index (c : T.Base)) hw hu h (F.readings.isOpen_domain c)
    (φ := (extChartAt I (c : T.Base)).symm)
    ((contMDiffOn_extChartAt_symm (n := ∞) (I := I) (M := N) (Refined.toBase (c : T.Base))).mono
      (Refined.extChartAt_target_subset (c : T.Base)))
    fun _ hy => Refined.toBase_symm_mem (c : T.Base) hy

end MetricBundle

end FurtherProofs.InstantonKnot
