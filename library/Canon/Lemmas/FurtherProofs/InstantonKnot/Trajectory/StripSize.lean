/-
Norms of sections of a cylinder on strips.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TimeIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Series
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SupBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.ExpDecays
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Strip

/-!
# Norms on strips

The norms in `L²` of a section of a cylinder over a closed manifold, with its covariant derivatives
up to an order, on the strips of a given width.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.stripSize`: the norm.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_orderSize_le_stripSize`: pointwise bounds.
* `FurtherProofs.InstantonKnot.MetricBundle.expDecays_zero_stripSize`: a section whose
  derivative in the direction of the line decays exponentially is bounded.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory Module Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Norms on a set which is covered by two others. -/
private theorem eLpNorm_restrict_le_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v w : Set α} (hu : MeasurableSet u) (hv : MeasurableSet v) (hw : MeasurableSet w)
    {h : α → ℝ≥0∞} (hh : Measurable h) (huvw : u ⊆ v ∪ w) :
    eLpNorm h 2 (μ.restrict u) ≤ eLpNorm h 2 (μ.restrict v) + eLpNorm h 2 (μ.restrict w) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hu, ← eLpNorm_indicator_eq_eLpNorm_restrict hv,
    ← eLpNorm_indicator_eq_eLpNorm_restrict hw]
  refine le_trans (eLpNorm_mono_enorm fun x => ?_) (eLpNorm_add_le
    (hh.indicator hv).aestronglyMeasurable (hh.indicator hw).aestronglyMeasurable one_le_two)
  rw [enorm_eq_self, enorm_eq_self]
  refine indicator_apply_le' (fun hx => ?_) fun _ => zero_le
  rcases huvw hx with h1 | h1
  · exact (indicator_of_mem h1 h).ge.trans le_self_add
  · exact (indicator_of_mem h1 h).ge.trans le_add_self

/-- Integrals over the first factor of a product. -/
private theorem eLpNorm_lintegral_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ κ : Measure α} {ν : Measure β} [SFinite μ] [SFinite κ] [SFinite ν] {h : α × β → ℝ≥0∞}
    (hh : Measurable h) : eLpNorm (fun p : α × β => ∫⁻ r, h (r, p.2) ∂μ) 2 (κ.prod ν) ≤
      (κ univ * μ univ) ^ (1 / 2 : ℝ) * eLpNorm h 2 (μ.prod ν) := by
  have h1 (y : β) : (∫⁻ r, h (r, y) ∂μ) ^ (2 : ℝ) ≤ μ univ * ∫⁻ r, h (r, y) ^ (2 : ℝ) ∂μ := by
    have h2 := ENNReal.rpow_le_rpow (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
      (hh.comp (measurable_prodMk_right (y := y))).aestronglyMeasurable (μ := μ)) zero_le_two
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
      eLpNorm_one_eq_lintegral_enorm, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero
        ENNReal.ofNat_ne_top, ← ENNReal.rpow_mul] at h2
    norm_num at h2
    simpa only [ENNReal.rpow_two, mul_comm (μ univ)] using h2
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
    ← ENNReal.mul_rpow_of_nonneg _ _ one_half_pos.le]
  refine ENNReal.rpow_le_rpow ?_ one_half_pos.le
  simp only [enorm_eq_self]
  have h2 : Measurable fun p : α × β => (∫⁻ r, h (r, p.2) ∂μ) ^ (2 : ℝ) :=
    (hh.lintegral_prod_left'.comp measurable_snd).pow_const _
  rw [lintegral_prod _ h2.aemeasurable, lintegral_prod_symm _ (hh.pow_const _).aemeasurable,
    mul_assoc, ← lintegral_const_mul _ (hh.pow_const _).lintegral_prod_left']
  change ∫⁻ _, ∫⁻ y, (∫⁻ r, h (r, y) ∂μ) ^ (2 : ℝ) ∂ν ∂κ ≤ _
  rw [lintegral_const, mul_comm]
  exact mul_le_mul' le_rfl (lintegral_mono h1)

namespace MetricBundle

/-- The derivatives of a smooth section are bounded on compact sets. -/
theorem IsSmooth.exists_orderSize_le_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {f : M → V}
    (hf : F.IsSmooth f) {K : Set M} (hK : IsCompact K) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ x ∈ K, F.orderSize m f x ≤ C := by
  rcases K.eq_empty_or_nonempty with rfl | h0
  · exact ⟨0, fun x hx => hx.elim⟩
  · obtain ⟨y, -, hy⟩ := hK.exists_isMaxOn h0 (hf.continuous_orderSize m).continuousOn
    exact ⟨(F.orderSize m f y).toNNReal, fun x hx =>
      (hy hx).trans_eq (ENNReal.coe_toNNReal (F.orderSize_ne_top f m y)).symm⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {G : MetricBundle T V} {m m' : ℕ} {f : ℝ × N → V} {r r' s s' : ℝ}

/-- The norm in `L²` of a section of a cylinder with its derivatives up to the order `m`, on the
strip with the times which are at most `r` away from `s`. -/
def stripSize (G : MetricBundle T V) (m : ℕ) (f : ℝ × N → V) (r s : ℝ) : ℝ≥0∞ :=
  eLpNorm (G.cylinder.orderSize m f) 2 (T.cylinder.volume.restrict (strip N r s))

/-- The norm grows with the order. -/
theorem stripSize_le_stripSize (h : m ≤ m') : G.stripSize m f r s ≤ G.stripSize m' f r s :=
  eLpNorm_mono_enorm fun _ => orderSize_le_orderSize h

/-- The norm grows with the strip. -/
theorem stripSize_mono (h : |s - s'| + r ≤ r') : G.stripSize m f r s ≤ G.stripSize m f r' s' :=
  eLpNorm_mono_measure _ (Measure.restrict_mono (strip_subset_strip h) le_rfl)

variable [BoundarylessManifold I N] [CompactSpace N] [T2Space N]

omit [CompactSpace N] [T2Space N] [BoundarylessManifold I N] in
/-- A long strip is covered by three short ones. -/
private theorem stripSize_three_le (hf : G.cylinder.IsSmooth f) : G.stripSize m f 3 s ≤
    G.stripSize m f 1 (s - 2) + (G.stripSize m f 1 s + G.stripSize m f 1 (s + 2)) := by
  have hm := measurable_orderSize m hf
  have h (r s : ℝ) : MeasurableSet (strip N r s) := isClosed_strip.measurableSet
  refine (eLpNorm_restrict_le_add (v := strip N 1 (s - 2)) (w := strip N 1 s ∪ strip N 1 (s + 2))
    (h _ _) (h _ _) ((h _ _).union (h _ _)) hm fun p hp => ?_).trans (add_le_add le_rfl
      (eLpNorm_restrict_le_add ((h _ _).union (h _ _)) (h _ _) (h _ _) hm subset_rfl))
  simp only [mem_union, mem_strip, abs_le] at hp ⊢
  rcases le_total p.1 (s - 1) with h1 | h1
  · exact .inl ⟨by linarith, by linarith⟩
  rcases le_total p.1 (s + 1) with h2 | h2
  · exact .inr (.inl ⟨by linarith, by linarith⟩)
  · exact .inr (.inr ⟨by linarith, by linarith⟩)

omit [CompactSpace N] [T2Space N] [BoundarylessManifold I N] in
/-- Decay on long strips. -/
theorem _root_.FurtherProofs.InstantonKnot.ExpDecays.stripSize_three {δ ε : ℝ} (hε : |ε| = 1)
    (hf : G.cylinder.IsSmooth f) (h : ExpDecays δ fun s => G.stripSize m f 1 (ε * s)) :
    ExpDecays δ fun s => G.stripSize m f 3 (ε * s) := by
  refine ((h.comp_add (-2)).add (h.add (h.comp_add 2))).mono (Eventually.of_forall fun s =>
    (stripSize_three_le hf).trans_eq ?_)
  rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl
  · simp only [one_mul, sub_eq_add_neg]
  · rw [add_left_comm, add_comm (G.stripSize m f 1 _), add_left_comm]
    ring_nf

omit [CompactSpace N] [T2Space N] in
/-- Norms on translated strips. -/
theorem stripSize_add [SecondCountableTopology N] (hf : G.cylinder.IsSmooth f) (m : ℕ)
    (r s c : ℝ) : G.stripSize m (fun p => f (p.1 + c, p.2)) r s = G.stripSize m f r (s + c) :=
  Eq.trans (congrArg (eLpNorm · 2 _) (funext (orderSize_comp_add hf m c)))
    (T.eLpNorm_strip_add (G.cylinder.orderSize m f) 2 r s c)

/-- **Pointwise bounds on strips.** -/
theorem exists_orderSize_le_stripSize [SecondCountableTopology N] (G : MetricBundle T V) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ f, G.cylinder.IsSmooth f → ∀ p : ℝ × N,
      G.cylinder.orderSize m f p ≤ C * G.stripSize (m + finrank ℝ (ℝ × E)) f 1 p.1 := by
  obtain ⟨C, hC⟩ := G.cylinder.exists_orderSize_le_eLpNorm (isCompact_strip (N := N) (r := 0)
    (s := 0)) (strip_subset_interior one_pos) m
  refine ⟨C, fun f hf p => ?_⟩
  have h1 := hC _ (hf.comp_add p.1) (0, p.2) (by simp [mem_strip])
  rwa [orderSize_comp_add hf, zero_add, ← stripSize, stripSize_add hf, zero_add] at h1

omit [T2Space N] in
/-- The norms are finite. -/
theorem stripSize_ne_top (hf : G.cylinder.IsSmooth f) (m : ℕ) (r s : ℝ) :
    G.stripSize m f r s ≠ ⊤ := by
  obtain ⟨C, hC⟩ := hf.exists_orderSize_le_of_isCompact
    (isCompact_strip (N := N) (r := r) (s := s)) m
  refine ((eLpNorm_mono_enorm_ae (g := fun _ : ℝ × N => (C : ℝ≥0∞)) ((ae_restrict_iff'
    isClosed_strip.measurableSet).2 (ae_of_all _ fun p hp => hC p hp))).trans_lt ?_).ne
  rw [eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top (by simp) (ENNReal.rpow_lt_top_of_nonneg (by positivity)
    isCompact_strip.measure_ne_top)

omit [CompactSpace N] [T2Space N] in
/-- **The growth of a section** from a strip to one nearby. -/
theorem stripSize_add_le [SecondCountableTopology N] (hf : G.cylinder.IsSmooth f) (m : ℕ)
    (s : ℝ) {c : ℝ} (hc : |c| ≤ 1) : G.stripSize m f 1 (s + c) ≤ G.stripSize m f 1 s +
      3 * G.stripSize m (fun p => _root_.deriv (fun r => f (r, p.2)) p.1) 2 s := by
  rw [abs_le] at hc
  set h := G.cylinder.orderSize m fun p => _root_.deriv (fun r => f (r, p.2)) p.1
  have hd : G.cylinder.IsSmooth fun p => _root_.deriv (fun r => f (r, p.2)) p.1 := by
    convert hf.cylinder_deriv_zero using 1
    exact funext fun p => (cylinder_deriv_zero (hf.isDiffAt p)).symm
  have hh : Measurable h := measurable_orderSize m hd
  have hv (r s : ℝ) : T.cylinder.volume.restrict (strip N r s) =
      (MeasureTheory.volume.restrict (Icc (s - r) (s + r))).prod T.volume := by
    rw [strip, T.volume_cylinder, ← Measure.prod_restrict, Measure.restrict_univ]
  have h1 (p : ℝ × N) (hp : p ∈ strip N 1 (s + c)) : G.cylinder.orderSize m f p ≤
      G.cylinder.orderSize m f (p.1 + -c, p.2) + ∫⁻ r in Icc (s - 2) (s + 2), h (r, p.2) := by
    rw [mem_strip, abs_le] at hp
    refine (G.orderSize_cylinder_le m hf (p.1 + -c) p.1 p.2).trans
      (add_le_add le_rfl (lintegral_mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc ?_ ?_))))
    · constructor <;> linarith
    · constructor <;> linarith
  refine (eLpNorm_mono_enorm_ae (g := fun p => G.cylinder.orderSize m f (p.1 + -c, p.2) +
    ∫⁻ r in Icc (s - 2) (s + 2), h (r, p.2)) ((ae_restrict_iff'
      isClosed_strip.measurableSet).2 (ae_of_all _ h1))).trans ?_
  refine (eLpNorm_add_le ((measurable_orderSize m hf).comp
    ((measurable_fst.add_const _).prodMk measurable_snd)).aestronglyMeasurable
      (hh.lintegral_prod_left'.comp measurable_snd).aestronglyMeasurable one_le_two).trans
        (add_le_add ?_ ?_)
  · exact ((T.eLpNorm_strip_add (G.cylinder.orderSize m f) 2 1 (s + c) (-c)).trans (by
      rw [add_neg_cancel_right]; rfl)).le
  · rw [hv]
    refine (eLpNorm_lintegral_le hh).trans ?_
    rw [← hv]
    refine mul_le_mul' ?_ le_rfl
    rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    refine (ENNReal.rpow_le_rpow (y := 3 ^ (2 : ℝ)) ?_ one_half_pos.le).trans_eq ?_
    · ring_nf
      norm_num
    · rw [← ENNReal.rpow_mul]
      norm_num

omit [T2Space N] in
/-- **A section is bounded** on all late strips, if its derivative in the direction of the line
decays exponentially. -/
theorem expDecays_zero_stripSize [SecondCountableTopology N] (hf : G.cylinder.IsSmooth f)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : |ε| = 1) (h : ExpDecays δ fun s =>
      G.stripSize m (fun p => _root_.deriv (fun r => f (r, p.2)) p.1) 2 (ε * s)) :
    ExpDecays 0 fun s => G.stripSize m f 1 (ε * s) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨a, ha⟩ := eventually_atTop.1 hC
  have hδ1 : Real.exp (-δ) < 1 := by simpa using hδ
  set c := 3 * C / (1 - Real.exp (-δ))
  have hc : 0 ≤ c := div_nonneg (by positivity) (by linarith)
  have hc1 : 3 * C + c * Real.exp (-δ) = c := by
    have : c * (1 - Real.exp (-δ)) = 3 * C := div_mul_cancel₀ _ (by linarith)
    linarith
  set B := G.stripSize m f 2 (ε * (a + 1)) + ENNReal.ofReal (c * Real.exp (-δ * a))
  have h1 (k : ℕ) : ∀ s, a + k ≤ s → s ≤ a + k + 1 →
      G.stripSize m f 1 (ε * s) + ENNReal.ofReal (c * Real.exp (-δ * s)) ≤ B := by
    induction k with
    | zero =>
      refine fun s h1 h2 => add_le_add (stripSize_mono ?_) (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc))
      · simp only [Nat.cast_zero, add_zero] at h1 h2
        rw [← mul_sub, abs_mul, hε, one_mul, abs_of_nonpos (by linarith)]
        linarith
      · simp only [Nat.cast_zero, add_zero] at h1
        nlinarith
    | succ k ih =>
      intro s h1 h2
      push_cast at h1 h2
      refine le_trans ?_ (ih (s - 1) (by linarith) (by linarith))
      have hs : a ≤ s - 1 := by linarith [k.cast_nonneg (α := ℝ)]
      have h3 := stripSize_add_le hf m (ε * (s - 1)) hε.le
      rw [mul_sub, mul_one, sub_add_cancel, ← mul_sub_one] at h3
      refine (add_le_add (h3.trans (add_le_add le_rfl (mul_le_mul' le_rfl (ha _ hs))))
        le_rfl).trans ?_
      rw [add_assoc]
      refine add_le_add le_rfl (le_of_eq ?_)
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine congrArg ENNReal.ofReal ?_
      have h4 : Real.exp (-δ * s) = Real.exp (-δ) * Real.exp (-δ * (s - 1)) := by
        rw [← Real.exp_add]
        ring_nf
      rw [h4]
      linear_combination Real.exp (-δ * (s - 1)) * hc1
  refine expDecays_zero_iff.2 ⟨B.toNNReal, (eventually_ge_atTop a).mono fun s hs => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2
    ⟨stripSize_ne_top hf m _ _, ENNReal.ofReal_ne_top⟩)]
  refine le_self_add.trans (h1 ⌊s - a⌋₊ s ?_ ?_)
  · linarith [Nat.floor_le (sub_nonneg.2 hs)]
  · linarith [Nat.lt_floor_add_one (s - a)]

end MetricBundle

end FurtherProofs.InstantonKnot
