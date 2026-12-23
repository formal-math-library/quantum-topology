/-
Connections whose slices on the ends have a gap.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.End
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.GaugeSequence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.ClosedGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.FarGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.GapTransform

/-!
# The gap on manifolds with cylindrical ends

Let the slices of a connection on the ends of a manifold bound test sections by their covariant
derivatives, from some time on and with one constant.  Then so does the connection.  This is the
case if the slices are close to transforms of finitely many connections without parallel sections.
The constants only depend on the time after which this holds.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_hasGap_of_forall`: it is enough to bound test
  sections on the ends.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_hasGap`: connections whose slices have a gap.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_hasGap_of_near`: connections with limits without
  parallel sections.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)}
  {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J}

/-- Measurable functions on one end. -/
theorem MetricFrame.End.aemeasurable_comp (e : T.End J) {S : Set ℝ} (hS : ∀ s ∈ S, 0 < e.sign * s)
    {f : M → ℝ≥0∞} (hf : AEMeasurable f T.volume) :
    AEMeasurable (fun p => f (e.map p))
      ((MeasureTheory.volume.restrict S).prod e.frame.volume) := by
  have h1 : S ×ˢ univ ⊆ e.map.source := fun p hp => (e.mem_source_map p).2 (hS _ hp.1)
  have h2 : AEMeasurable (fun p => f (e.map p))
      (e.frame.cylinder.volume.restrict (S ×ˢ univ)) := by
    refine AEMeasurable.mono_measure (AEMeasurable.comp_aemeasurable ?_
      e.isIdentification.aemeasurable) (Measure.restrict_mono h1 le_rfl)
    rw [e.isIdentification.map_restrict]
    exact hf.restrict
  rwa [MetricFrame.volume_cylinder, ← Measure.prod_restrict, Measure.restrict_univ] at h2

namespace IsEndSystem

/-- The integral over one end from the time `t` on. -/
theorem setLIntegral_end (h : IsEndSystem τ Φ) (k : κ) {t : ℝ} (ht : 0 ≤ t) {f : M → ℝ≥0∞}
    (hf : AEMeasurable f T.volume) : ∫⁻ x in (Φ k).map.target ∩ {x | t < τ x}, f x ∂T.volume =
      ∫⁻ s in {s | t < (Φ k).sign * s}, ∫⁻ y, f ((Φ k).map (s, y)) ∂(Φ k).frame.volume := by
  have hO : MeasurableSet {x | t < τ x} :=
    (isOpen_lt continuous_const h.contMDiff.continuous).measurableSet
  have hS : MeasurableSet {s : ℝ | t < (Φ k).sign * s} :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_id)).measurableSet
  have hsub : {s | t < (Φ k).sign * s} ×ˢ univ ⊆ (Φ k).map.source := fun p hp =>
    ((Φ k).mem_source_map p).2 (ht.trans_lt hp.1)
  have h1 := (Φ k).isIdentification.lintegral_comp (hf.indicator hO)
  rw [setLIntegral_indicator hO, inter_comm] at h1
  rw [← h1]
  have h2 : EqOn (fun p => {x | t < τ x}.indicator f ((Φ k).map p))
      (({s | t < (Φ k).sign * s} ×ˢ univ).indicator fun p => f ((Φ k).map p))
      (Φ k).map.source := fun p hp => by
    have h3 : t < τ ((Φ k).map p) ↔ p ∈ {s | t < (Φ k).sign * s} ×ˢ univ := by
      rw [h.apply_map k p hp]
      simp
    by_cases h4 : t < τ ((Φ k).map p)
    · exact (indicator_of_mem (show _ ∈ {x | t < τ x} from h4) f).trans
        (indicator_of_mem (h3.1 h4) fun p => f ((Φ k).map p)).symm
    · exact (indicator_of_notMem (show _ ∉ {x | t < τ x} from h4) f).trans
        (indicator_of_notMem (fun h5 => h4 (h3.2 h5)) fun p => f ((Φ k).map p)).symm
  rw [setLIntegral_congr_fun (Φ k).map.open_source.measurableSet h2,
    setLIntegral_indicator (hS.prod MeasurableSet.univ), inter_eq_self_of_subset_left hsub,
    MetricFrame.volume_cylinder, ← Measure.prod_restrict, Measure.restrict_univ]
  exact lintegral_prod _ ((Φ k).aemeasurable_comp (fun s hs => ht.trans_lt hs) hf)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] in
/-- A connected manifold with an end has points far out. -/
theorem exists_lt_of_isClopen [PreconnectedSpace M] (h : IsEndSystem τ Φ) (k : κ)
    [Nonempty (Φ k).Slice] (t : ℝ) {U : Set M} (hU : IsClopen U) (hne : U.Nonempty) :
    ∃ x ∈ U, t < τ x := by
  obtain ⟨y⟩ := ‹Nonempty (Φ k).Slice›
  have h1 : (Φ k).sign * ((Φ k).sign * (max t 0 + 1)) = max t 0 + 1 := by
    rw [← mul_assoc, (Φ k).sign_mul_self, one_mul]
  refine ⟨(Φ k).map ((Φ k).sign * (max t 0 + 1), y), hU.eq_univ hne ▸ mem_univ _, ?_⟩
  rw [h.apply_map k _ (((Φ k).mem_source_map _).2 (by rw [h1]; positivity)), h1]
  linarith [le_max_left t 0]

variable [Countable κ]

/-- Integrals over the ends are compared end by end. -/
theorem setLIntegral_le_of_forall (h : IsEndSystem τ Φ) {t : ℝ} (ht : 0 ≤ t) {f g : M → ℝ≥0∞}
    (hf : AEMeasurable f T.volume) (hg : AEMeasurable g T.volume) {C : ℝ≥0}
    (hle : ∀ k, ∫⁻ s in {s | t < (Φ k).sign * s}, ∫⁻ y, f ((Φ k).map (s, y)) ∂(Φ k).frame.volume ≤
      C * ∫⁻ s in {s | t < (Φ k).sign * s}, ∫⁻ y, g ((Φ k).map (s, y)) ∂(Φ k).frame.volume) :
    ∫⁻ x in {x | t < τ x}, f x ∂T.volume ≤ C * ∫⁻ x in {x | t < τ x}, g x ∂T.volume := by
  have hO : MeasurableSet {x | t < τ x} :=
    (isOpen_lt continuous_const h.contMDiff.continuous).measurableSet
  have h1 (f : M → ℝ≥0∞) : ∫⁻ x in {x | t < τ x}, f x ∂T.volume =
      ∑' k, ∫⁻ x in (Φ k).map.target ∩ {x | t < τ x}, f x ∂T.volume := by
    rw [← lintegral_iUnion (fun k => (Φ k).map.open_target.measurableSet.inter hO)
      fun k l hkl => (h.disjoint hkl).mono inter_subset_left inter_subset_left, ← iUnion_inter,
      h.iUnion_target, inter_eq_self_of_subset_right (show {x | t < τ x} ⊆ {x | 0 < τ x} from
        fun x hx => ht.trans_lt hx)]
  rw [h1, h1, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [h.setLIntegral_end k ht hf, h.setLIntegral_end k ht hg]
  exact hle k

/-- Integrals over the ends are compared slice by slice. -/
theorem setLIntegral_le (h : IsEndSystem τ Φ) {t : ℝ} (ht : 0 ≤ t) {f g : M → ℝ≥0∞}
    (hf : AEMeasurable f T.volume) (hg : AEMeasurable g T.volume) {C : ℝ≥0}
    (hle : ∀ k s, t < (Φ k).sign * s → ∫⁻ y, f ((Φ k).map (s, y)) ∂(Φ k).frame.volume ≤
      C * ∫⁻ y, g ((Φ k).map (s, y)) ∂(Φ k).frame.volume) :
    ∫⁻ x in {x | t < τ x}, f x ∂T.volume ≤ C * ∫⁻ x in {x | t < τ x}, g x ∂T.volume := by
  refine h.setLIntegral_le_of_forall ht hf hg fun k => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact setLIntegral_mono' (isOpen_lt continuous_const
    (continuous_const.mul continuous_id)).measurableSet fun s hs => hle k s hs

end IsEndSystem

namespace QuaternionBundle

variable {F : QuaternionBundle T} {A : M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} {φ : M → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] in
/-- The covariant derivative along the slices of an end. -/
theorem covForm_slice {e : T.End J} {F' : QuaternionBundle e.frame}
    (hF : F'.cylinder.IsIdentification F.toMetricBundle e.map) {s : ℝ} {y : e.Slice}
    (hp : (s, y) ∈ e.map.source) (hφ : F.IsDiffAt φ (e.map (s, y))) (i : Fin n) :
    F'.covForm (fun y => toLp 2 fun j => A (e.map (s, y)) j.succ) (fun y => φ (e.map (s, y))) y i =
      F.covForm A φ (e.map (s, y)) i.succ := by
  rw [covForm_apply, covForm_apply, ← hF.deriv_comp hp hφ]
  exact congrArg (· + _)
    (MetricBundle.cylinder_deriv_succ ((hF.isDiffAt_comp_iff hp).2 hφ) i).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] in
/-- The slices of a test section. -/
theorem IsTest.slice {e : T.End J} {F' : QuaternionBundle e.frame}
    (hF : F'.cylinder.IsIdentification F.toMetricBundle e.map) {s : ℝ} (hs : 0 < e.sign * s)
    (hφ : F.IsTest φ) : F'.IsTest fun y => φ (e.map (s, y)) where
  isSmooth := MetricBundle.isSmooth_iff.2 fun y => by
    have h1 := (hF.contMDiffAt_read_comp_iff ((e.mem_source_map (s, y)).2 hs)
      (T.mem_source_index _) (e.frame.cylinder.mem_source_index (s, y))).2
        (hφ.isSmooth.isSmoothAt _)
    exact (MetricBundle.isSmoothAt_iff (F := F'.toMetricBundle) (x := y)
      (e.frame.cylinder.mem_source_index (s, y))).2 (ContMDiffAt.comp (f := fun y => (s, y)) y h1
        (contMDiffAt_const.prodMk contMDiffAt_id))
  hasCompactSupport := HasCompactSupport.of_compactSpace _
  re_eq_zero y := hφ.re_eq_zero _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [J.Boundaryless] in
/-- A gap of a slice bounds test sections of the manifold there. -/
theorem HasGap.lintegral_slice_le {e : T.End J} {F' : QuaternionBundle e.frame}
    (hF : F'.cylinder.IsIdentification F.toMetricBundle e.map) {s : ℝ} (hs : 0 < e.sign * s)
    {C : ℝ≥0} (h : F'.HasGap (fun y => toLp 2 fun j => A (e.map (s, y)) j.succ) C)
    (hφ : F.IsTest φ) : ∫⁻ y, ‖φ (e.map (s, y))‖ₑ ^ 2 ∂e.frame.volume ≤
      (C ^ 2 : ℝ≥0) * ∫⁻ y, ‖F.covForm A φ (e.map (s, y))‖ₑ ^ 2 ∂e.frame.volume := by
  set ψ : e.Slice → ℍ[ℝ] := fun y => φ (e.map (s, y))
  have h1 : eLpNorm ψ 2 e.frame.volume ≤
      C * eLpNorm (fun y => F.covForm A φ (e.map (s, y))) 2 e.frame.volume := by
    refine (h ψ (hφ.slice hF hs)).trans (mul_le_mul' le_rfl (eLpNorm_mono fun y => ?_))
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      (le_add_of_nonneg_left (sq_nonneg _))
    rw [covForm_slice hF ((e.mem_source_map _).2 hs) (hφ.isSmooth.isDiffAt _)]
  have h2 := pow_le_pow_left' h1 2
  have h3 := PropertyP.eLpNorm_pow_eq_lintegral ψ e.frame.volume 2
  have h4 := PropertyP.eLpNorm_pow_eq_lintegral (fun y => F.covForm A φ (e.map (s, y)))
    e.frame.volume 2
  rw [Nat.cast_ofNat] at h3 h4
  rw [mul_pow, h3, h4] at h2
  exact_mod_cast h2

end QuaternionBundle

namespace IsEndSystem

open QuaternionBundle

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Countable κ]

/-- It is enough to bound test sections on the ends. -/
theorem exists_hasGap_of_forall (h : IsEndSystem τ Φ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, t + 1 < τ x) :
    ∃ D : ℝ≥0, ∀ (F : QuaternionBundle T) (A : M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]) (C : ℝ≥0),
      F.IsConnection A → (∀ φ, F.IsTest φ → ∀ k, ∫⁻ s in {s | t < (Φ k).sign * s},
        ∫⁻ y, ‖φ ((Φ k).map (s, y))‖ₑ ^ 2 ∂(Φ k).frame.volume ≤
          (C ^ 2 : ℝ≥0) * ∫⁻ s in {s | t < (Φ k).sign * s},
            ∫⁻ y, ‖F.covForm A φ ((Φ k).map (s, y))‖ₑ ^ 2 ∂(Φ k).frame.volume) →
      F.HasGap A (D * (1 + C)) := by
  obtain ⟨D, hD⟩ := T.exists_hasGap ⟨h.contMDiff, h.isCompact_le, h.exists_frameDeriv_le⟩ ht
  refine ⟨D, fun F A C hA hC => hD F A C hA.2 fun φ hφ => ?_⟩
  have h1 := hφ.memLp 2
  have h2 := hφ.memLp_covForm (fun K hK => hA.1.memLp_restrict ∞ hK) 2
  refine le_trans ?_ (mul_le_mul' le_rfl (eLpNorm_mono_measure _ (Measure.restrict_le_self
    (s := {x | t < τ x}))))
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow]
  have h3 := PropertyP.eLpNorm_pow_eq_lintegral φ (T.volume.restrict {x | t < τ x}) 2
  have h4 := PropertyP.eLpNorm_pow_eq_lintegral (F.covForm A φ) (T.volume.restrict {x | t < τ x}) 2
  rw [Nat.cast_ofNat] at h3 h4
  rw [h3, h4]
  exact (h.setLIntegral_le_of_forall ht0 (h1.1.enorm.pow_const 2) (h2.1.enorm.pow_const 2)
    (hC φ hφ)).trans_eq (by rw [ENNReal.coe_pow])

/-- **The gap on manifolds with cylindrical ends**: it is enough that the slices on the ends have a
gap from some time on. -/
theorem exists_hasGap (h : IsEndSystem τ Φ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, t + 1 < τ x) :
    ∃ D : ℝ≥0, ∀ (F : QuaternionBundle T) (F' : ∀ k, QuaternionBundle (Φ k).frame),
      (∀ k, (F' k).cylinder.IsIdentification F.toMetricBundle (Φ k).map) →
      ∀ (A : M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]) (C : ℝ≥0), F.IsConnection A →
        (∀ k s, t < (Φ k).sign * s →
          (F' k).HasGap (fun y => toLp 2 fun j => A ((Φ k).map (s, y)) j.succ) C) →
        F.HasGap A (D * (1 + C)) := by
  obtain ⟨D, hD⟩ := h.exists_hasGap_of_forall ht0 ht
  refine ⟨D, fun F F' hF A C hA hC => hD F A C hA fun φ hφ k => ?_⟩
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact setLIntegral_mono' (isOpen_lt continuous_const
    (continuous_const.mul continuous_id)).measurableSet fun s hs =>
      (hC k s hs).lintegral_slice_le (hF k) (ht0.trans_lt hs) hφ

omit [Countable κ] in
/-- **Connections with limits without parallel sections**: if the slices on each end are close to
transforms of finitely many connections without parallel sections from some time on, then there is a
gap.  The constant only depends on this time. -/
theorem exists_hasGap_of_near [Finite κ]
    (h : IsEndSystem τ Φ) (ht : ∀ (t : ℝ) (U : Set M), IsClopen U → U.Nonempty → ∃ x ∈ U, t < τ x)
    {F : QuaternionBundle T} {F' : ∀ k, QuaternionBundle (Φ k).frame}
    (hF : ∀ k, (F' k).cylinder.IsIdentification F.toMetricBundle (Φ k).map)
    {𝓧 : ∀ k, Set ((Φ k).Slice → PiLp 2 fun _ : Fin n => ℍ[ℝ])} (h𝓧 : ∀ k, (𝓧 k).Finite)
    (h0 : ∀ k, ∀ x ∈ 𝓧 k, (F' k).IsConnection x ∧
      ∀ φ, (F' k).IsTest φ → (F' k).covForm x φ = 0 → φ = 0) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ t : ℝ, ∃ C : ℝ≥0, ∀ A : M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ],
      F.IsConnection A → (∀ k s, t < (Φ k).sign * s → ∃ x ∈ 𝓧 k, ∃ u ∈ (F' k).gaugeGroup, ∀ y,
        ‖(F' k).gaugeTransform u (fun y => toLp 2 fun j => A ((Φ k).map (s, y)) j.succ) y - x y‖ ≤
          δ) → F.HasGap A C := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ k, ∀ x ∈ 𝓧 k, (F' k).HasGap x C :=
    (Filter.eventually_all.2 fun k => (Filter.eventually_all_finite (h𝓧 k)).2 fun x hx => by
      obtain ⟨C, hC⟩ := (h0 k x hx).1.exists_hasGap (h0 k x hx).2
      exact (Filter.eventually_ge_atTop C).mono fun _ => hC.mono).exists
  refine ⟨(4 * (C + 1))⁻¹, by positivity, fun t => ?_⟩
  obtain ⟨D, hD⟩ := h.exists_hasGap (le_max_right t 0) (ht _)
  refine ⟨D * (1 + 2 * C), fun A hA hAx => hD F F' hF A _ hA fun k s hs => ?_⟩
  obtain ⟨x, hx, u, hu, hux⟩ := hAx k s ((le_max_left _ _).trans_lt hs)
  set B : (Φ k).Slice → PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
    fun y => toLp 2 fun j => A ((Φ k).map (s, y)) j.succ
  have hc : Continuous fun y => (Φ k).map (s, y) := (Φ k).map.continuousOn.comp_continuous
    (by fun_prop) fun y => ((Φ k).mem_source_map _).2 ((le_max_right _ _).trans_lt hs)
  have hL : Continuous fun a : PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ] =>
      (toLp 2 fun j => a j.succ : PiLp 2 fun _ : Fin n => ℍ[ℝ]) := by fun_prop
  have hB : StronglyMeasurable B :=
    hL.comp_stronglyMeasurable (hA.1.stronglyMeasurable.comp_measurable hc.measurable)
  have h1 : (F' k).HasGap ((F' k).gaugeTransform u B) (2 * C) :=
    (hC k x hx).of_norm_sub_le (fun K hK => (h0 k x hx).1.1.memLp_restrict ∞ hK)
      (stronglyMeasurable_gaugeTransform hu.1 hB).aestronglyMeasurable hux (by
        rw [mul_left_comm, mul_inv, mul_inv_cancel_left₀ four_ne_zero]
        exact mul_inv_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) zero_le)
  obtain ⟨v, hv, hvB⟩ := IsGaugeEquivalent.symm (F := F' k) (A := B) ⟨u, hu, rfl⟩
  exact hvB ▸ h1.gaugeTransform hv

end IsEndSystem

end FurtherProofs.InstantonKnot
