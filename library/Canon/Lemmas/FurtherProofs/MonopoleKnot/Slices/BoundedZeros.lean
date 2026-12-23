/-
Zeros of the Seiberg-Witten equations with gauge fixing are smooth and bounded.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SecondSliceMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationIntegral
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Decaying
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.LinearPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.EndEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Regularity.Family
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Regularity.Variations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.SecondOrder.Metrics
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Tail
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SliceCondition
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slices.Equation

/-!
# Zeros of the equation with gauge fixing are bounded

Let a field tend to smooth pairs on the ends of a four-manifold.  A zero of the equation with gauge
fixing near this field is a variation of class `L²_2`.  It is smooth.  Far out on the ends the
equation does not depend on the time, so translates of the variation solve the equation on the
cylinder.  They tend to zero in `L²_1`, hence their derivatives are bounded.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.exists_orderSize_le_of_linearisation`: variations which
  solve the equations far out are bounded with all derivatives.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.exists_isSecondJet_of_eq_zero`: zeros are smooth.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsAdapted.exists_isSecondJet_isBounded`: zeros
  are bounded with all derivatives.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {u v : M → PairSpace}

namespace SpincBundle.End

/-- A smooth pair on an end is a smooth pair on the cylinder from the time one on. -/
private theorem exists_isSmooth_comp_eq (e : S.End) (hv : S.pairs.IsSmooth v) :
    ∃ V, e.datum.spinc.pairs.IsSmooth V ∧
      ∀ p : ℝ × e.datum.Slice, 1 ≤ e.sign * p.1 → V p = v (e.map p) := by
  obtain ⟨c, z, hz, hcz⟩ := e.exists_contMDiff_path hv
  refine ⟨e.datum.pathEquiv (c, z), SliceDatum.isSmooth_pathEquiv.2 hz, fun p hp => ?_⟩
  exact (e.datum.pathEquiv_congr (b := (e.time v, e.slice v)) (hcz _ hp).1 (hcz _ hp).2).trans
    (e.toPath_time_slice v p)

/-- The cylinder at later times and the end. -/
private def later (e : S.End) (t : ℝ) : OpenPartialHomeomorph (ℝ × e.datum.Slice) M :=
  (translate e.datum.Slice t).trans e.map

private theorem later_apply (e : S.End) (t : ℝ) (p : ℝ × e.datum.Slice) :
    e.later t p = e.map (p.1 + t, p.2) := rfl

private theorem mem_source_later (e : S.End) {t : ℝ} {p : ℝ × e.datum.Slice}
    (hp : 0 < e.sign * (p.1 + t)) : p ∈ (e.later t).source :=
  ⟨mem_univ p, (e.toMetricEnd.mem_source_map (p.1 + t, p.2)).2 hp⟩

private theorem isIdentification_later (e : S.End) (t : ℝ) :
    e.datum.spinc.pairs.IsIdentification S.pairs (e.later t) :=
  (e.datum.isIdentification_pairs t).trans e.isIdentification_pairs

/-- A pair on the cylinder at later times. -/
private theorem comp_translate_eventuallyEq {e : S.End} {V : ℝ × e.datum.Slice → PairSpace}
    (hV : ∀ p : ℝ × e.datum.Slice, 1 ≤ e.sign * p.1 → V p = v (e.map p)) {t : ℝ}
    {p : ℝ × e.datum.Slice} (hp : 1 < e.sign * (p.1 + t)) :
    V ∘ translate e.datum.Slice t =ᶠ[𝓝 p] v ∘ e.later t := by
  have h1 : Continuous fun q : ℝ × e.datum.Slice => e.sign * (q.1 + t) := by fun_prop
  filter_upwards [(isOpen_lt continuous_const h1).mem_nhds hp] with q hq
  exact hV (q.1 + t, q.2) (le_of_lt hq)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The norm far out on an end. -/
private theorem tendsto_eLpNorm_later (e : S.End) {τ : M → ℝ} (hτ : Measurable τ)
    (hτe : ∀ p ∈ e.map.source, τ (e.map p) = e.sign * p.1) {g : M → ℝ} (hg : MemLp g 2 T.volume)
    {t : ℕ → ℝ} {K : Set (ℝ × e.datum.Slice)}
    (hK : ∀ c, ∀ᶠ n in atTop, ∀ p ∈ K, c < e.sign * (p.1 + t n)) :
    Tendsto (fun n => eLpNorm (g ∘ e.later (t n)) 2 (e.datum.metric.cylinder.volume.restrict K))
      atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨r, hr⟩ := ((PropertyP.tendsto_eLpNorm_indicator_le hτ two_ne_zero ENNReal.ofNat_ne_top
    hg).eventually_le_const hε).exists
  filter_upwards [hK (max r 0)] with n hn
  have h1 (p) (hp : p ∈ K) := max_lt_iff.1 (hn p hp)
  rw [← (e.isIdentification_later (t n)).toIsIdentification.eLpNorm_image
    (fun p hp => e.mem_source_later (h1 p hp).2) g 2]
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_le measurable_const hτ)] at hr
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl)).trans hr
  rintro _ ⟨p, hp, rfl⟩
  exact (h1 p hp).1.le.trans_eq (hτe (p.1 + t n, p.2)
    ((e.toMetricEnd.mem_source_map (p.1 + t n, p.2)).2 (h1 p hp).2)).symm

/-- **Variations far out on an end** are bounded along each sequence of times. -/
private theorem exists_eventually_orderSize_map_le (e : S.End) {τ : M → ℝ} (hτ : Measurable τ)
    (hτe : ∀ p ∈ e.map.source, τ (e.map p) = e.sign * p.1) (hu : S.pairs.IsSmooth u)
    (hv : S.pairs.IsSmooth v) {x : MonopoleFloer.Field e.datum.Slice}
    (hx : IsSmoothField x) {u₀ : M → PairSpace} (hu₀ : S.pairs.IsSmooth u₀) {R : ℝ}
    (hu₀x : ∀ t, R < e.sign * t → e.time u₀ t = 0 ∧ e.slice u₀ t = x) {δ : ℝ}
    (hδ : 0 < δ) (huu₀ : ∀ m, ∃ C : ℝ≥0, ∀ y,
      S.pairs.orderSize m (u - u₀) y ≤ C * ENNReal.ofReal (Real.exp (-δ * τ y)))
    (hv1 : eLpNorm (S.pairs.orderSize 1 v) 2 T.volume ≠ ⊤)
    (h0 : ∀ p : ℝ × e.datum.Slice, R < e.sign * p.1 → S.linearisation u v (e.map p) +
      (1 / 2 : ℝ) • pairProduct (v (e.map p)) (v (e.map p)) +
        (e.term 1 (fun z => u z + v z) (e.map p) - e.term 1 u (e.map p)) = 0)
    {t : ℕ → ℝ} (ht : Tendsto (fun n => e.sign * t n) atTop atTop) (m : ℕ) :
    ∃ A : ℝ≥0, ∀ᶠ n in atTop, ∀ y, S.pairs.orderSize m v (e.map (t n, y)) ≤ A := by
  have hw : S.pairs.IsSmooth (u - u₀) := hu.sub hu₀
  obtain ⟨U, hU, hUu⟩ := e.exists_isSmooth_comp_eq hu
  obtain ⟨V, hV, hVv⟩ := e.exists_isSmooth_comp_eq hv
  have h1 {W : ℝ × e.datum.Slice → PairSpace} (hW : e.datum.spinc.pairs.IsSmooth W) (n : ℕ) :
      e.datum.spinc.pairs.IsSmooth (W ∘ translate e.datum.Slice (t n)) :=
    MetricBundle.isSmooth_iff.2 fun q =>
      ((e.datum.isIdentification_pairs (t n)).isSmoothAt_comp_iff (mem_univ q)).2 (hW.isSmoothAt _)
  -- compact sets move far out
  have h2 {K : Set (ℝ × e.datum.Slice)} (hK : IsCompact K) : ∃ B, ∀ n, ∀ p ∈ K,
      e.sign * t n - B ≤ e.sign * (p.1 + t n) := by
    obtain ⟨B, hB⟩ := hK.bddBelow_image (f := fun p : ℝ × e.datum.Slice => e.sign * p.1)
      (by fun_prop)
    exact ⟨-B, fun n p hp => by linarith [hB (mem_image_of_mem _ hp)]⟩
  have h3 {K : Set (ℝ × e.datum.Slice)} (hK : IsCompact K) (c : ℝ) :
      ∀ᶠ n in atTop, ∀ p ∈ K, c < e.sign * (p.1 + t n) := by
    obtain ⟨B, hB⟩ := h2 hK
    filter_upwards [ht.eventually_gt_atTop (c + B)] with n hn p hp
    exact (lt_sub_iff_add_lt.2 hn).trans_le (hB n p hp)
  have h4 {w : M → PairSpace} (hw : S.pairs.IsSmooth w) {W : ℝ × e.datum.Slice → PairSpace}
      (hWw : ∀ p : ℝ × e.datum.Slice, 1 ≤ e.sign * p.1 → W p = w (e.map p)) (m n : ℕ)
      {p : ℝ × e.datum.Slice} (hp : 1 < e.sign * (p.1 + t n)) :
      e.datum.spinc.pairs.orderSize m (W ∘ translate e.datum.Slice (t n)) p =
        S.pairs.orderSize m w (e.later (t n) p) := by
    rw [MetricBundle.orderSize_congr_of_eventuallyEq m (comp_translate_eventuallyEq hWw hp)]
    exact (e.isIdentification_later (t n)).orderSize_comp m
      (e.mem_source_later (zero_lt_one.trans hp)) (hw.isSmoothAt _)
  refine (exists_eventually_orderSize_le ((e.datum.family ℝ).neckTerm ())
    (e.datum.isSmooth_pathEquiv_const hx) (h1 hU) (h1 hV) (fun m K hK => ?_) (fun K hK => ?_)
    (fun K hK => ?_) m (K := {0} ×ˢ univ) (isCompact_singleton.prod isCompact_univ)).imp
      fun A hA => ?_
  · obtain ⟨C, hC⟩ := huu₀ m
    obtain ⟨B, hB⟩ := h2 hK
    refine ⟨fun n => C * (Real.exp (-δ * (e.sign * t n - B))).toNNReal, ?_, ?_⟩
    · have h5 : Tendsto (fun n => -δ * (e.sign * t n - B)) atTop atBot :=
        (tendsto_atTop_add_const_right _ (-B) ht).const_mul_atTop_of_neg (neg_neg_of_pos hδ)
      simpa using (tendsto_real_toNNReal (Real.tendsto_exp_atBot.comp h5)).const_mul C
    · filter_upwards [h3 hK (max R 1)] with n hn p hp
      have h5 := hn p hp
      have h6 : (fun q => (U ∘ translate e.datum.Slice (t n)) q -
          e.datum.pathEquiv (0, fun _ => x) q) =ᶠ[𝓝 p] (u - u₀) ∘ e.later (t n) := by
        have h6 : Continuous fun q : ℝ × e.datum.Slice => e.sign * (q.1 + t n) := by fun_prop
        filter_upwards [(isOpen_lt continuous_const h6).mem_nhds h5] with q hq
        obtain ⟨hqR, hq1⟩ := max_lt_iff.1 hq
        obtain ⟨h7, h8⟩ := hu₀x _ hqR
        exact congrArg₂ (· - ·) (hUu (q.1 + t n, q.2) hq1.le)
          ((e.datum.pathEquiv_congr (a := (0, fun _ => x)) (b := (e.time u₀, e.slice u₀))
            (p := (q.1 + t n, q.2)) h7.symm h8.symm).trans
              (e.toPath_time_slice u₀ (q.1 + t n, q.2)))
      rw [MetricBundle.orderSize_congr_of_eventuallyEq m h6,
        (e.isIdentification_later (t n)).orderSize_comp m (e.mem_source_later
          (zero_lt_one.trans ((le_max_right _ _).trans_lt h5))) (hw.isSmoothAt _)]
      refine (hC _).trans ?_
      rw [ENNReal.coe_mul]
      refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      have h7 : τ (e.later (t n) p) = e.sign * (p.1 + t n) := hτe _ ((e.toMetricEnd.mem_source_map
        (p.1 + t n, p.2)).2 (zero_lt_one.trans ((le_max_right _ _).trans_lt h5)))
      rw [h7]
      nlinarith [hB n p hp]
  · have h5 (y : M) : ‖(S.pairs.orderSize 1 v y).toReal‖ₑ = S.pairs.orderSize 1 v y := by
      rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (S.pairs.orderSize_ne_top v 1 y)]
    have h6 : MemLp (fun y => (S.pairs.orderSize 1 v y).toReal) 2 T.volume :=
      ⟨(MetricBundle.measurable_orderSize 1 hv).ennreal_toReal.aestronglyMeasurable,
        (eLpNorm_congr_enorm_ae (ae_of_all _ h5)).trans_lt hv1.lt_top⟩
    refine (e.tendsto_eLpNorm_later hτ hτe h6 fun c => h3 hK c).congr' ?_
    filter_upwards [h3 hK 1] with n hn
    refine eLpNorm_congr_enorm_ae (ae_restrict_of_forall_mem hK.measurableSet fun p hp => ?_)
    exact (h5 _).trans (h4 hv hVv 1 n (hn p hp)).symm
  · filter_upwards [h3 hK (max R 1)] with n hn p hp
    have h5 := hn p hp
    have h6 := h0 (p.1 + t n, p.2) ((le_max_left _ _).trans_lt h5)
    have hp1 := (le_max_right _ _).trans_lt h5
    have h7 {w : M → PairSpace} {W : ℝ × e.datum.Slice → PairSpace}
        (hWw : ∀ p : ℝ × e.datum.Slice, 1 ≤ e.sign * p.1 → W p = w (e.map p)) :
        ((e.datum.family ℝ).neckTerm ()).term ((e.datum.family ℝ).neckTerm ()).weight
          (W ∘ translate e.datum.Slice (t n)) p = e.term 1 w (e.map (p.1 + t n, p.2)) := by
      have h8 : (p.1 + t n, p.2) ∈ e.map.source :=
        (e.toMetricEnd.mem_source_map (p.1 + t n, p.2)).2 (zero_lt_one.trans hp1)
      refine (if_pos (mem_univ p)).trans (Eq.trans ?_ (if_pos (e.map.map_source h8)).symm)
      rw [e.map.left_inv h8]
      refine congrArg ((1 : ℝ) • ·) (Eq.trans ?_ (e.datum.pathEquiv_congr
        (a := (0, fun _ => e.datum.perturbation (e.slice w (p.1 + t n)))) rfl rfl))
      refine e.datum.pathEquiv_congr (b := (0, fun _ => e.datum.perturbation _)) rfl
        (congrArg e.datum.perturbation (SliceDatum.slices_congr fun y => ?_))
      exact hWw (p.1 + t n, y) hp1.le
    have h8 (i : Fin 4) : e.datum.spinc.pairs.deriv i (V ∘ translate e.datum.Slice (t n)) p =
        S.pairs.deriv i v (e.map (p.1 + t n, p.2)) := by
      rw [MetricBundle.deriv_congr_of_eventuallyEq (comp_translate_eventuallyEq hVv hp1)]
      exact (e.isIdentification_later (t n)).deriv_comp (e.mem_source_later (zero_lt_one.trans hp1))
        (hv.isDiffAt _) i
    have h9 : (U ∘ translate e.datum.Slice (t n)) p = u (e.map (p.1 + t n, p.2)) := hUu _ hp1.le
    have h10 : (V ∘ translate e.datum.Slice (t n)) p = v (e.map (p.1 + t n, p.2)) := hVv _ hp1.le
    have h11 := h7 (w := fun y => u y + v y) (W := fun p => U p + V p) fun p hp =>
      congrArg₂ (· + ·) (hUu p hp) (hVv p hp)
    rw [← h6]
    simp only [linearisation, h8, h9, h10, h7 hUu]
    exact congrArg (fun z => _ + (z - _)) h11
  · filter_upwards [hA, h3 (K := {0} ×ˢ univ) (isCompact_singleton.prod isCompact_univ) 1]
      with n hn hn' y
    have h5 := hn (0, y) ⟨rfl, mem_univ y⟩
    rw [h4 hv hVv m n (hn' (0, y) ⟨rfl, mem_univ y⟩)] at h5
    have h6 : e.later (t n) (0, y) = e.map (t n, y) := by rw [e.later_apply, zero_add]
    rwa [h6] at h5

end SpincBundle.End

namespace SpincBundle

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {κ : Type*}
  [Finite κ] {τ : M → ℝ} {Φ : κ → S.End}
  (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) {x : ∀ k, MonopoleFloer.Field (Φ k).datum.Slice}
  (hx : ∀ k, IsSmoothField (x k))
include h hx

/-- **Variations of class `L²_1` which solve the equations far out** are bounded with all
derivatives. -/
theorem exists_orderSize_le_of_linearisation (hu : S.pairs.IsSmooth u)
    (hux : ∀ k, ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic u (x k) r δ) (hv : S.pairs.IsSmooth v)
    (hv1 : eLpNorm (S.pairs.orderSize 1 v) 2 T.volume ≠ ⊤) {R : ℝ}
    (h0 : ∀ k (p : ℝ × (Φ k).datum.Slice), R < (Φ k).sign * p.1 →
      S.linearisation u v ((Φ k).map p) +
        (1 / 2 : ℝ) • pairProduct (v ((Φ k).map p)) (v ((Φ k).map p)) +
          ((Φ k).term 1 (fun z => u z + v z) ((Φ k).map p) - (Φ k).term 1 u ((Φ k).map p)) = 0)
    (m : ℕ) : ∃ C : ℝ≥0, ∀ y, S.pairs.orderSize m v y ≤ C := by
  obtain ⟨u₀, R₀, hu₀, hu₀x⟩ := exists_isSmooth_eq h hx
  obtain ⟨δ, hδ, h1⟩ := exists_orderSize_le_exp h (w := u - u₀) (hu.sub hu₀) fun k => by
    obtain ⟨r, δ, hδ, hr⟩ := hux k
    exact ⟨_, δ, hδ, End.IsAsymptotic.sub_of_eq (u := u₀) (by rwa [add_sub_cancel]) (hu₀x k)⟩
  have h2 (k : κ) : ∃ (A : ℝ≥0) (r : ℝ), ∀ p : ℝ × (Φ k).datum.Slice, r < (Φ k).sign * p.1 →
      S.pairs.orderSize m v ((Φ k).map p) ≤ A := by
    by_contra! h2
    choose p hp hpA using fun n : ℕ => h2 n n
    obtain ⟨A, hA⟩ := (Φ k).exists_eventually_orderSize_map_le h.contMDiff.continuous.measurable
      (h.apply_map k) hu hv (hx k) hu₀ (R := max R R₀)
      (fun t ht => hu₀x k t ((le_max_right _ _).trans_lt ht)) hδ h1 hv1
      (fun p hp => h0 k p ((le_max_left _ _).trans_lt hp)) (t := fun n => (p n).1)
      (tendsto_atTop_mono (fun n => (hp n).le) tendsto_natCast_atTop_atTop) m
    obtain ⟨n, hn, hnA⟩ := (hA.and (tendsto_natCast_atTop_atTop.eventually_gt_atTop A)).exists
    exact ((ENNReal.coe_lt_coe.2 hnA).trans (hpA n)).not_ge (hn (p n).2)
  choose A r hA using h2
  obtain ⟨A₀, hA₀⟩ := (finite_range A).bddAbove
  obtain ⟨r₀, hr₀⟩ := (finite_range r).bddAbove
  obtain ⟨C, hC⟩ := hv.exists_orderSize_le_of_isCompact (h.isCompact_le (max r₀ 0)) m
  refine ⟨max C A₀, fun y => ?_⟩
  rcases le_or_gt (τ y) (max r₀ 0) with hy | hy
  · exact (hC y hy).trans (ENNReal.coe_le_coe.2 (le_max_left _ _))
  · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (x := y) ((le_max_right _ _).trans_lt hy)
    rw [h.apply_map k p hp] at hy
    exact (hA k p ((hr₀ ⟨k, rfl⟩).trans_lt ((le_max_left _ _).trans_lt hy))).trans
      (ENNReal.coe_le_coe.2 ((hA₀ ⟨k, rfl⟩).trans (le_max_right _ _)))

end SpincBundle

namespace SpincBundle.Family

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ}
  {c : Λ → (M → PairSpace) → Φ} {l₀ l : Λ}
  {Ψ : Λ × S.pairs.secondJets → S.targets.jets} {J : S.pairs.secondJets}

/-- **Zeros of the equation with gauge fixing are smooth.** -/
theorem exists_isSecondJet_of_eq_zero (hu : S.pairs.IsSmooth u)
    (hΨ : (P.problem c).IsSecondEquation S.targets (l₀, u) Ψ) (h0 : Ψ (l, J) = 0) :
    ∃ v, S.pairs.IsSecondJet J.1 v ∧ ∀ x, S.theory.equation (P.metric (l₀ + l)) (u + v) x +
      P.term (l₀ + l) (u + v) x + S.theory.fixing (P.metric (l₀ + l)) u v x = 0 := by
  have h1 {K : S.pairs.secondJets} {w : M → PairSpace} (hK : S.pairs.IsSecondJet K.1 w) :
      S.targets.jetValue (Ψ (l, K)) =ᵐ[T.volume] fun x =>
        S.theory.equation (P.metric (l₀ + l)) (u + w) x + P.term (l₀ + l) (u + w) x +
          S.theory.fixing (P.metric (l₀ + l)) u w x :=
    (hΨ.coeFn_apply l hK).mono fun x hx =>
      hx.trans ((P.problem c).sliceEquation_add (l₀, u) l w x)
  obtain ⟨K, hK, hKJ⟩ := mem_closure_iff_seq_limit.1 J.2
  choose w hw hKw using hK
  let K' (k : ℕ) : S.pairs.secondJets :=
    ⟨K k, S.pairs.compactSecondJets.le_topologicalClosure ⟨w k, hw k, hKw k⟩⟩
  have h2 : Tendsto K' atTop (𝓝 J) := tendsto_subtype_rng.2 hKJ
  have h3 : Tendsto (fun k => S.targets.jetValue (Ψ (l, K' k))) atTop (𝓝 0) := by
    have hc : Continuous Ψ := ContDiff.continuous (𝕜 := ℝ) (E := Λ × S.pairs.secondJets)
      (n := ∞) hΨ.contDiff
    simpa only [Function.comp_def, h0, map_zero] using
      ((S.targets.jetValue.continuous.comp hc).tendsto (l, J)).comp
        (tendsto_const_nhds.prodMk_nhds h2)
  obtain ⟨v, hv⟩ := P.exists_isJet_of_tendsto (l₀ + l) hu (K := fun k => S.pairs.toJet (K' k))
    (J := S.pairs.toJet J) (fun k => (hKw k).fst) ((S.pairs.toJet.continuous.tendsto J).comp h2)
    ⟨fun k => (Lp.memLp _).ae_eq (h1 (K := K' k) (hKw k)), .zero, by
      refine (((continuous_enorm.tendsto _).comp h3).congr fun k => ?_).trans_eq ?_
      · refine (Lp.enorm_def _).trans (eLpNorm_congr_ae ?_)
        simpa using h1 (K := K' k) (hKw k)
      · rw [enorm_zero]⟩
  have hJv : S.pairs.IsSecondJet J.1 v := hv.isSmooth.isSecondJet hv.fst_ae_eq
  have hG := P.isSmoothFamily_metric
  refine ⟨v, hJv, fun x => ?_⟩
  have h4 : S.targets.IsSmooth fun x => S.theory.equation (P.metric (l₀ + l)) (u + v) x +
      P.term (l₀ + l) (u + v) x + S.theory.fixing (P.metric (l₀ + l)) u v x :=
    (((isSmoothFamily_theory_equation hG (hu.add hv.isSmooth)).isSmooth (mem_univ _)).add
      ((MetricBundle.IsSmoothFamily.isSmooth (F := S.targets) (P.contMDiffOn_form ·)
        (mem_univ _)).add (MetricBundle.isSmooth_sum _ fun m =>
          ((P.neckTerm m).isSmooth_term (hu.add hv.isSmooth)).const_smul _))).add
      ((isSmoothFamily_fixing hG hu hv.isSmooth).isSmooth (mem_univ _))
  have h5 : (fun x => ‖S.theory.equation (P.metric (l₀ + l)) (u + v) x +
      P.term (l₀ + l) (u + v) x + S.theory.fixing (P.metric (l₀ + l)) u v x‖) =ᵐ[T.volume]
      fun _ => (0 : ℝ) := by
    filter_upwards [h1 hJv, Lp.coeFn_zero PairSpace 2 T.volume] with x h5 h6
    refine norm_eq_zero.2 (h5.symm.trans (Eq.trans ?_ h6))
    exact congrArg (fun f : Lp PairSpace 2 T.volume => f x)
      ((congrArg S.targets.jetValue h0).trans (map_zero _))
  exact norm_eq_zero.1 (congrFun
    ((h4.continuous_norm.ae_eq_iff_eq T.volume continuous_const).1 h5) x)

/-- **Zeros of the equation with gauge fixing are bounded** with all derivatives. -/
theorem IsAdapted.exists_isSecondJet_isBounded {κ : Type*} [Finite κ] {τ : M → ℝ} {e : κ → S.End}
    (hP : P.IsAdapted e) (h : IsEndSystem τ fun k => (e k).toMetricEnd)
    {x : ∀ k, MonopoleFloer.Field (e k).datum.Slice} (hx : ∀ k, IsSmoothField (x k))
    (hu : IsAsymptotic e u x) (hu0 : HasCompactSupport ((P.problem c).equation (l₀, u)))
    (hΨ : (P.problem c).IsSecondEquation S.targets (l₀, u) Ψ) (h0 : Ψ (l, J) = 0) :
    ∃ v, S.pairs.IsSecondJet J.1 v ∧ S.pairs.IsBounded v ∧
      ∀ m, ∃ C : ℝ≥0, ∀ y, S.pairs.orderSize m v y ≤ C := by
  obtain ⟨v, hJ, hv0⟩ := exists_isSecondJet_of_eq_zero hu.1 hΨ h0
  have hv : S.pairs.IsSmooth v := hJ.fst.isSmooth
  have huv : S.pairs.IsSmooth (u + v) := hu.1.add hv
  obtain ⟨R, -, hR⟩ := hP.exists_equation_eq h
  obtain ⟨R', hR'⟩ := P.isCompact_core.bddAbove_image h.contMDiff.continuous.continuousOn
  obtain ⟨R'', hR''⟩ := hu0.isCompact.bddAbove_image h.contMDiff.continuous.continuousOn
  suffices h2 : ∀ m, ∃ C : ℝ≥0, ∀ y, S.pairs.orderSize m v y ≤ C by
    obtain ⟨C, hC⟩ := h2 1
    refine ⟨v, hJ, ⟨hv, C, fun y => ?_⟩, h2⟩
    have h1 := hC y
    rw [MetricBundle.orderSize_succ, MetricBundle.orderSize_zero] at h1
    exact ⟨enorm_le_coe.1 (le_self_add.trans h1), enorm_le_coe.1 (le_add_self.trans h1)⟩
  refine exists_orderSize_le_of_linearisation h hx hu.1 hu.2 hv ?_
    (R := max (max R 0) (max R' R'')) fun k p hp => ?_
  · have h1 : MemLp v 2 T.volume := (Lp.memLp _).ae_eq hJ.fst.fst_ae_eq
    have h2 : MemLp (S.pairs.gradient v) 2 T.volume := (Lp.memLp _).ae_eq hJ.fst.snd_ae_eq
    refine ((eLpNorm_congr_enorm_ae (ae_of_all _ fun y => ?_)).trans_lt (h1.norm.add h2.norm).2).ne
    rw [MetricBundle.orderSize_succ, MetricBundle.orderSize_zero, enorm_eq_self]
    refine Eq.symm ((Real.enorm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_)
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
  · obtain ⟨h1, h2⟩ := max_lt_iff.1 hp
    obtain ⟨h1, h3⟩ := max_lt_iff.1 h1
    obtain ⟨h2, h4⟩ := max_lt_iff.1 h2
    have h5 : p ∈ (e k).map.source := ((e k).toMetricEnd.mem_source_map p).2 h3
    have h6 {K : Set M} {r : ℝ} (hr : r ∈ upperBounds (τ '' K)) (h7 : r < (e k).sign * p.1) :
        (e k).map p ∉ K := fun h8 =>
      ((hr (mem_image_of_mem τ h8)).trans_lt h7).ne (h.apply_map k p h5)
    have h7 (l : Λ) {w : M → PairSpace} (hw : S.pairs.IsSmooth w) :
        S.theory.equation (P.metric l) w ((e k).map p) + P.term l w ((e k).map p) =
          S.equation w ((e k).map p) + (e k).term 1 w ((e k).map p) := by
      have h7 := hR k l w _ p.2 hw h1
      rwa [← mul_assoc, (e k).sign_mul_self, one_mul] at h7
    have h8 := hv0 ((e k).map p)
    have h9 : S.equation u ((e k).map p) + (e k).term 1 u ((e k).map p) = 0 :=
      (h7 l₀ hu.1).symm.trans (image_eq_zero_of_notMem_tsupport
        (f := (P.problem c).equation (l₀, u)) (h6 hR'' h4))
    have h10 : S.equation (u + v) ((e k).map p) + fixing T u v ((e k).map p) = _ :=
      equation_add (hu.1.isDiffAt _) (hv.isDiffAt _)
    rw [h7 (l₀ + l) huv, theory_fixing_eq hv] at h8
    · refine Eq.trans ?_ ((congrArg₂ (· - ·) h8 h9).trans (sub_self 0))
      rw [add_right_comm _ _ (fixing T u v _), h10]
      change _ + ((e k).term 1 (u + v) _ - _) = _
      abel
    · filter_upwards [P.isCompact_core.isClosed.isOpen_compl.mem_nhds (h6 hR' h2)] with y hy
        using P.metric_eq_one _ hy

end SpincBundle.Family

end FurtherProofs.MonopoleKnot
