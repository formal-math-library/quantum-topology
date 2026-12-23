/-
The energy of monopoles on four-manifolds with ends and the functional of their limits.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Family
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.EndEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.SliceDerivative
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.FunctionalLimit

/-!
# The functional of the limits

The energy of a monopole with limits is bounded by the functional of the limits.  For limits in one
class of critical points the functional changes by spectral flows.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.End.flow_gaugeField`,
  `FurtherProofs.MonopoleKnot.SpincBundle.End.flow_eq`: the flow between pairs of one class.
* `FurtherProofs.MonopoleKnot.SpincBundle.End.IsAsymptotic.tendsto_functional`: the functional of
  the slices.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.exists_energy_le_of_isAsymptotic`: the energy.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {v : M → PairSpace}

/-- **The functional of the slices** of a field tends to that of its limit. -/
theorem SpincBundle.End.IsAsymptotic.tendsto_functional {e : S.End}
    {x : MonopoleFloer.Field e.datum.Slice} {r δ : ℝ} (h : e.IsAsymptotic v x r δ) (hδ : 0 < δ)
    (hv : S.pairs.IsSmooth v) (hx : IsSmoothField x) :
    Tendsto (fun s => e.datum.functional (e.slice v (e.sign * s))) atTop
      (𝓝 (e.datum.functional x)) := by
  obtain ⟨C, hC⟩ := h.exists_fieldNorm_slice_sub_le hv hx 3
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨ε, hε, h1⟩ := SliceDatum.exists_abs_functional_sub_le_of_near hx (half_pos hη)
  have h2 : Tendsto (fun s => C * Real.exp (-δ * s)) atTop (𝓝 0) :=
    mul_zero C ▸ (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul C
  filter_upwards [h2.eventually_le_const hε, eventually_gt_atTop (max r 0)] with s hs hsr
  have h3 : e.sign * (e.sign * s) = s := by rw [← mul_assoc, e.sign_mul_self, one_mul]
  have h4 := hC (e.sign * s) (h3.symm ▸ hsr)
  rw [h3] at h4
  refine (h1 _ (e.toNeck.isSmoothField_slice hv ((e.mem_times _).2 ?_)) (h4.trans hs)).trans_lt
    (half_lt_self hη)
  rw [h3]
  exact (le_max_right _ _).trans_lt hsr

/-- **The curvature is gauge invariant.** -/
theorem SpincBundle.curvature_gauge [BoundarylessManifold I M] {g : M → ℂ}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ x, ‖g x‖ = 1) (hv : S.pairs.IsSmooth v) (i j : Fin 4)
    (x : M) : S.curvature (fun y => (gauge T g v y).fst) i j x =
      S.curvature (fun y => (v y).fst) i j x := by
  have h2 (i : Fin 4) : (MetricBundle.trivial T ℝ).forms.deriv i
      (fun y => (gauge T g v y).fst) x = (MetricBundle.trivial T ℝ).forms.deriv i
        (fun y => (v y).fst) x - (MetricBundle.trivial T ℝ).forms.deriv i (gaugeForm T g) x :=
    MetricBundle.deriv_sub (MetricBundle.isDiffAt_prod.1 (hv.isDiffAt x)).1
      ((isSmooth_gaugeForm hg h1).isDiffAt x)
  have h3 := extDeriv_gaugeForm (T := T) (hg x) (norm_ne_zero_iff.1 (by rw [h1]; simp)) i j
  rw [MetricBundle.extDeriv] at h3
  rw [curvature, curvature, MetricBundle.extDeriv, MetricBundle.extDeriv, h2, h2, PiLp.sub_apply,
    PiLp.sub_apply, sub_sub_sub_comm, h3, sub_zero]

/-- **The flow between gauge equivalent pairs** is the change of the functional, up to a factor. -/
theorem SpincBundle.End.flow_gaugeField (e : S.End) {g : e.datum.Slice → ℂ}
    (hg : g ∈ gaugeGroup e.datum.Slice) {x : MonopoleFloer.Field e.datum.Slice}
    (hx : IsSmoothField x) :
    2 * Real.pi ^ 2 * e.flow x (gaugeField e.datum.isLocalFrameOn e.datum.field g x) = e.sign *
      (e.datum.functional (gaugeField e.datum.isLocalFrameOn e.datum.field g x) -
        e.datum.functional x) := by
  have h1 := SliceDatum.flow_gaugeField hg hx
  have h2 := SliceDatum.flow_add hx (isSmoothField_gaugeField (SeibergWitten.contMDiff_direction
    e.datum.isLocalFrameOn e.datum.field e.datum.contMDiff_field e.datum.field_ne_zero) hg hx) hx
  rw [SliceDatum.flow_self hx] at h2
  rw [flow]
  rcases mul_self_eq_one_iff.1 e.sign_mul_self with h3 | h3
  · rw [if_pos (by rw [h3]; norm_num), h3, one_mul, h1]
  · rw [if_neg (by rw [h3]; norm_num), eq_neg_of_add_eq_zero_right h2, h3, ← h1]
    push_cast
    ring

/-- **The flow between pairs of one class** is the change of the functional, up to a factor. -/
theorem SpincBundle.End.flow_eq (e : S.End) {a : e.datum.CriticalClass}
    {x y : MonopoleFloer.Field e.datum.Slice} (hx : a.IsRepresentedBy x)
    (hy : a.IsRepresentedBy y) :
    2 * Real.pi ^ 2 * e.flow x y = e.sign * (e.datum.functional y - e.datum.functional x) := by
  obtain ⟨g, hg, rfl⟩ := hx.iff.1 hy
  exact e.flow_gaugeField hg hx.isMonopole.smooth

section Measure

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {κ : Type*} {Φ : κ → S.End} {τ : M → ℝ}
  (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) {Λ Ψ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] {P : S.Family Λ} (hP : P.IsAdapted Φ)
  {C : Λ → (M → PairSpace) → Ψ} (hC : S.theory.IsCondition C)

include h hP hC in
/-- **The energy of monopoles with limits** is bounded by the functional of the limits. -/
theorem SpincBundle.Family.exists_energy_le_of_isAsymptotic [Fintype κ] {K : Set Λ}
    (hK : IsCompact K) : ∃ R₀, ∀ R ≥ R₀, ∃ A c : ℝ, ∀ z : Λ × (M → PairSpace), z.1 ∈ K →
      (P.problem C).IsSolution z → ∀ w, IsGaugeEquivalent T z.2 w → S.theory.IsField w → ∀ x,
      IsAsymptotic Φ w x → (∀ k, IsSmoothField (x k)) →
      let B := A * (c - ∑ k, (Φ k).sign * (Φ k).datum.functional (x k))
      ∫ y in {y | τ y ≤ R}, (S.energyDensity (fun y => (z.2 y).fst) y + ‖(z.2 y).snd‖ ^ 4)
        ∂T.volume ≤ B ∧ ∀ k (s : ℝ), ∫ t in R..s, fieldInner (Φ k).datum.frame
          ((Φ k).gradient z.2 ((Φ k).sign * t)) ((Φ k).gradient z.2 ((Φ k).sign * t)) ≤ B := by
  obtain ⟨R₀, hR₀⟩ := exists_energy_le_until h P hP hK
  refine ⟨max R₀ 1, fun R hR => ?_⟩
  obtain ⟨A, -, c, hA⟩ := hR₀ R ((le_max_left _ _).trans hR)
  have hR1 : 0 < R := zero_lt_one.trans_le ((le_max_right _ _).trans hR)
  refine ⟨A, c, fun z hzK hz w hw hwF x hwx hx => ?_⟩
  intro B
  have h1 : (P.problem C).IsSolution (z.1, w) :=
    (((P.isGaugeInvariant_problem hC).isInvariant (K := univ) fun _ _ _ _ => trivial).mem_solutions
      (z := z) ⟨hz, trivial⟩ hwF hw).1
  have h2 (k : κ) : Tendsto (fun s => (Φ k).datum.functional ((Φ k).slice w ((Φ k).sign * s))) atTop
      (𝓝 ((Φ k).datum.functional (x k))) :=
    let ⟨_, _, hδ, h3⟩ := hwx.2 k
    h3.tendsto_functional hδ hwF.1 (hx k)
  set e : ℝ := ∫ y in {y | τ y ≤ R}, (S.energyDensity (fun y => (w y).fst) y + ‖(w y).snd‖ ^ 4)
    ∂T.volume
  set f : κ → ℝ → ℝ := fun k t => fieldInner (Φ k).datum.frame
    ((Φ k).gradient w ((Φ k).sign * t)) ((Φ k).gradient w ((Φ k).sign * t))
  have hf (k : κ) (t : ℝ) : 0 ≤ f k t := fieldInner_self_nonneg _ _
  have he : 0 ≤ e := integral_nonneg fun y =>
    add_nonneg (Finset.sum_nonneg fun i _ => by positivity) (by positivity)
  have h3 (s : ℝ) (hs : R ≤ s) : e + ∑ k, ∫ t in R..s, f k t ≤ B := by
    refine ge_of_tendsto ((tendsto_const_nhds.sub (tendsto_finsetSum _ fun k _ =>
      (h2 k).const_mul (Φ k).sign)).const_mul A) ?_
    filter_upwards [eventually_gt_atTop (max s (R + 2))] with b hb
    have hsb : s ≤ b := (le_max_left _ _).trans hb.le
    refine (add_le_add_right (Finset.sum_le_sum fun k _ => ?_) _).trans
      (hA z.1 hzK w (fun _ => b) hwF.1 (fun _ => (le_max_right _ _).trans_lt hb)
        fun y _ => congrFun h1.equation_eq_zero y)
    have h4 := isSmoothMap_gradient (SeibergWitten.contMDiff_direction (Φ k).datum.isLocalFrameOn
      (Φ k).datum.field (Φ k).datum.contMDiff_field (Φ k).datum.field_ne_zero)
        (Φ k).datum.isTame.smooth
    refine intervalIntegral.integral_mono_interval le_rfl hs hsb (Eventually.of_forall (hf k))
      (((Φ k).toNeck.continuousOn_fieldInner_slice hwF.1 h4 h4).comp
        (continuous_const_mul (Φ k).sign).continuousOn fun t ht =>
          ((Φ k).mem_times _).2 ?_).intervalIntegrable
    rw [← mul_assoc, (Φ k).sign_mul_self, one_mul]
    rw [uIcc_of_le (hs.trans hsb)] at ht
    exact hR1.trans_le ht.1
  have h4 : e ≤ B := by simpa using h3 R le_rfl
  have hzs : S.pairs.IsSmooth z.2 := hz.isField.1
  obtain ⟨g, hg, hg1, rfl⟩ := hw
  refine ⟨le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun y => ?_)) h4, fun k s => ?_⟩
  · have h5 : ‖(gauge T g z.2 y).snd‖ = ‖(z.2 y).snd‖ := by
      refine (norm_phase (g y) (z.2 y).snd).trans ?_
      rw [hg1, mul_one]
    simp only [energyDensity, curvature_gauge hg hg1 hzs, h5]
  rcases le_or_gt R s with hs | hs
  · have h5 : ∫ t in R..s, f k t ≤ B := by
      have h6 := Finset.single_le_sum (f := fun k => ∫ t in R..s, f k t) (fun k _ =>
        intervalIntegral.integral_nonneg hs fun t _ => hf k t) (Finset.mem_univ k)
      linarith [h3 s hs]
    refine le_of_eq_of_le (intervalIntegral.integral_congr fun t ht => ?_) h5
    rw [uIcc_of_le hs] at ht
    exact ((Φ k).toNeck.fieldInner_gradient_slice_gauge hg hg1 hzs (((Φ k).mem_times _).2
      (by rw [← mul_assoc, (Φ k).sign_mul_self, one_mul]; exact hR1.trans_le ht.1))).symm
  · refine (intervalIntegral.integral_symm _ _).trans_le ((neg_nonpos.2 ?_).trans (he.trans h4))
    exact intervalIntegral.integral_nonneg hs.le fun t _ => fieldInner_self_nonneg _ _

end Measure

end FurtherProofs.MonopoleKnot
