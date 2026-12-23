/-
All Riemannian metrics on an orbifold which are a given one off a compact set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Stretch
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Embedding
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Line
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FarOperators
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Operators for all metrics on an orbifold

The Riemannian metrics which only change a given one on a compact set, and are joined to it by a
straight line, form a contractible space.  An operator of first order whose symbol depends on the
metric moves with it, and does not change at the ends.  So coherent signs of such operators exist
for all metrics at once.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.Metric T`: the metrics which are `T` off a compact set.
* `FurtherProofs.Orbifold.MetricBundle.metricOperator F ha G`: the operator with the symbol
  `a` for the metric `G`.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.continuous_metricOperator`: the operators depend
  continuously on the metric.
* `FurtherProofs.Orbifold.MetricBundle.isSmallFarOut_metricOperator_sub`: the operators for
  two metrics are equal far out.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n}

/-- The Riemannian metrics which are equal to the metric `T` off a compact set, and are joined to it
by a straight line. -/
structure MetricFrame.Metric (T : MetricFrame I M n) extends T.Stretch where
  isStraight (x : M) : IsStraight (toFun x)
  exists_isCompact : ∃ K : Set M, IsCompact K ∧ ∀ x ∉ K, toFun x = 1

namespace MetricFrame.Metric

variable (G : T.Metric)

private theorem exists_abs_le : ∃ C : ℝ, ∀ x i j, |G.toFun x i j| ≤ C := by
  obtain ⟨K, hK, h⟩ := G.exists_isCompact
  obtain ⟨C, hC⟩ := Stretch.exists_abs_le G.toStretch hK
  refine ⟨max C 1, fun x i j => ?_⟩
  by_cases hx : x ∈ K
  · exact (hC x hx i j).trans (le_max_left _ _)
  · rw [h x hx, Matrix.one_apply]
    split_ifs <;> simp

/-- The entries of the difference to the first metric. -/
private def entries : lp (fun _ : M × Fin n × Fin n => ℝ) ∞ :=
  ⟨fun p => G.toFun p.1 p.2.1 p.2.2 - (1 : Matrix (Fin n) (Fin n) ℝ) p.2.1 p.2.2, by
    obtain ⟨C, hC⟩ := G.exists_abs_le
    refine memℓp_infty ⟨C + 1, forall_mem_range.2 fun ⟨x, i, j⟩ => ?_⟩
    refine (norm_sub_le _ _).trans (add_le_add (hC x i j) ?_)
    rw [Matrix.one_apply]
    split_ifs <;> simp⟩

private theorem injective_entries : Function.Injective (entries (T := T)) := fun G G' h => by
  have h1 : G.toFun = G'.toFun := funext fun x => Matrix.ext fun i j =>
    sub_left_injective (congrFun (congrArg Subtype.val h) (x, i, j))
  obtain ⟨G, _, _⟩ := G
  obtain ⟨G', _, _⟩ := G'
  obtain rfl : G = G' := Stretch.ext h1
  rfl

/-- Metrics are near each other if they are uniformly. -/
instance : TopologicalSpace T.Metric := .induced entries inferInstance

private theorem isEmbedding_entries : Topology.IsEmbedding (entries (T := T)) :=
  ⟨⟨rfl⟩, injective_entries⟩

/-- Means of two metrics. -/
private theorem smul_add_smul_mem (G G' : T.Metric) {a b : ℝ} (hab : a + b = 1)
    (h : ∀ x, IsStraight (a • G.toFun x + b • G'.toFun x)) :
    a • G.entries + b • G'.entries ∈ range (entries (T := T)) := by
  obtain rfl : a = 1 - b := by linarith
  refine ⟨⟨G.toStretch.line G'.toStretch b fun x => (h x).det_pos, h, ?_⟩,
    Subtype.ext (funext fun p => ?_)⟩
  · obtain ⟨K, hK, h⟩ := G.exists_isCompact
    obtain ⟨K', hK', h'⟩ := G'.exists_isCompact
    refine ⟨K ∪ K', hK.union hK', fun x hx => ?_⟩
    rw [Stretch.line_toFun, h x fun h => hx (.inl h), h' x fun h => hx (.inr h), ← add_smul, hab,
      one_smul]
  · show (1 - b) * G.toFun p.1 p.2.1 p.2.2 + b * G'.toFun p.1 p.2.1 p.2.2 - _ =
      (1 - b) * (G.toFun p.1 p.2.1 p.2.2 - _) + b * (G'.toFun p.1 p.2.1 p.2.2 - _)
    ring

instance : One T.Metric := ⟨1, fun _ => .one, ∅, isCompact_empty, fun _ _ => rfl⟩

instance : ContractibleSpace T.Metric :=
  have h : StarConvex ℝ (entries (1 : T.Metric)) (range (entries (T := T))) := by
    rintro _ ⟨G, rfl⟩ a b ha hb hab
    refine smul_add_smul_mem 1 G hab fun x => ?_
    obtain rfl : a = 1 - b := by linarith
    exact (G.isStraight x).shrink ⟨hb, by linarith⟩
  have := h.contractibleSpace ⟨_, mem_range_self 1⟩
  isEmbedding_entries.toHomeomorph.contractibleSpace

/-- Near metrics. -/
theorem eventually_abs_sub_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ G' : T.Metric in 𝓝 G, ∀ x i j, |G'.toFun x i j - G.toFun x i j| < ε := by
  have h := (isEmbedding_entries (T := T)).continuous.continuousAt.eventually
    (Metric.ball_mem_nhds G.entries hε)
  filter_upwards [h] with G' h x i j
  refine lt_of_le_of_lt ?_ h
  rw [dist_eq_norm]
  refine le_trans (congrArg abs ?_).le
    (lp.norm_apply_le_norm ENNReal.top_ne_zero (G'.entries - G.entries) (x, i, j))
  exact (sub_sub_sub_cancel_right _ _ _).symm

/-- Families of metrics which change a little if the parameter does. -/
theorem continuous_of_eventually {Z : Type*} [TopologicalSpace Z] {G : Z → T.Metric}
    (h : ∀ z, ∀ ε > 0, ∀ᶠ z' in 𝓝 z, ∀ x i j, |(G z').toFun x i j - (G z).toFun x i j| ≤ ε) :
    Continuous G := by
  refine (isEmbedding_entries (T := T)).continuous_iff.2 (continuous_iff_continuousAt.2 fun z =>
    Metric.tendsto_nhds.2 fun ε hε => ?_)
  filter_upwards [h z (ε / 2) (half_pos hε)] with z' h
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine (dist_eq_norm _ _).trans_le (lp.norm_le_of_forall_le (half_pos hε).le fun p => ?_)
  exact (congrArg abs (sub_sub_sub_cancel_right _ _ _)).trans_le (h p.1 p.2.1 p.2.2)

/-- Smooth families of metrics. -/
theorem _root_.FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily.continuous_metric
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {G : Λ → T.Metric}
    (hG : IsSmoothFamily fun l => (G l).toStretch) {K : Set M} (hK : IsCompact K)
    (h : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) : Continuous G := by
  refine continuous_of_eventually fun l ε hε => ?_
  filter_upwards [hG.eventually_abs_sub_le hK l hε] with l' h' x i j
  by_cases hx : x ∈ K
  · exact h' x hx i j
  · rw [h l' x hx, h l x hx, sub_self, abs_zero]
    exact hε.le

variable {X : Type*} [NormedAddCommGroup X] {a : Matrix (Fin n) (Fin n) ℝ → X}

/-- Continuous functions of matrices near those of a metric are near. -/
private theorem exists_norm_sub_le (ha : Continuous a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x A, (∀ i j, |A i j - G.toFun x i j| ≤ δ) → ‖a A - a (G.toFun x)‖ ≤ ε := by
  obtain ⟨C, hC⟩ := G.exists_abs_le
  let b (f : Fin n → Fin n → ℝ) : X := a (.of f)
  have hb : Continuous b := ha.comp continuous_id
  have h1 := (isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n =>
    isCompact_Icc (a := -(C + 1)) (b := C + 1)).uniformContinuousOn_of_continuous hb.continuousOn
  obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuousOn_iff_le.1 h1 ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun x A h => ?_⟩
  rw [← dist_eq_norm]
  refine h2 A (fun i _ j _ => abs_le.1 ?_) (G.toFun x) (fun i _ j _ => abs_le.1 ?_) ?_
  · have h4 := abs_add_le (A i j - G.toFun x i j) (G.toFun x i j)
    rw [sub_add_cancel] at h4
    linarith [hC x i j, (h i j).trans (min_le_right _ _)]
  · exact (hC x i j).trans (by linarith)
  · exact (dist_pi_le_iff hδ.le).2 fun i => (dist_pi_le_iff hδ.le).2 fun j =>
      (h i j).trans (min_le_left _ _)

/-- Continuous functions of the matrices of near metrics are near. -/
theorem eventually_norm_sub_le (ha : Continuous a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ G' : T.Metric in 𝓝 G, ∀ x, ‖a (G'.toFun x) - a (G.toFun x)‖ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := G.exists_norm_sub_le ha hε
  filter_upwards [G.eventually_abs_sub_lt hδ] with G' h' x
  exact h x _ fun i j => (h' x i j).le

/-- Continuous functions of the matrices of a metric are bounded. -/
theorem memLp [MeasurableSpace M] [BorelSpace M] (ha : Continuous a) (μ : Measure M) :
    MemLp (fun x => a (G.toFun x)) ∞ μ := by
  obtain ⟨C, hC⟩ := G.exists_abs_le
  obtain ⟨B, hB⟩ := (isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n =>
    isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn (f := fun f => a (.of f))
      (ha.comp continuous_id).continuousOn
  refine memLp_top_of_bound (ha.comp_stronglyMeasurable (measurable_pi_lambda _ fun i =>
    measurable_pi_lambda _ fun j =>
      (G.stronglyMeasurable_apply i j).measurable).stronglyMeasurable).aestronglyMeasurable B
        (ae_of_all _ fun x => hB (G.toFun x) fun i _ j _ => abs_le.1 (hC x i j))

/-- The matrices on the segments from `1` to those of a metric have determinants which are bounded
below. -/
private theorem exists_le_det : ∃ ε > 0, ∀ x, ∀ c ∈ Icc (0 : ℝ) 1,
    ε ≤ ((1 - c) • (1 : Matrix (Fin n) (Fin n) ℝ) + c • G.toFun x).det := by
  obtain ⟨K, hK, h⟩ := G.exists_isCompact
  have h0 (l : ℝ) : Real.smoothTransition l ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg l, Real.smoothTransition.le_one l⟩
  have h1 : Continuous fun z : ℝ × M => ((1 - Real.smoothTransition z.1) •
      (1 : Matrix (Fin n) (Fin n) ℝ) + Real.smoothTransition z.1 • G.toFun z.2).det :=
    ((isSmoothFamily_const (1 : T.Stretch)).line (isSmoothFamily_const G.toStretch)
      Real.smoothTransition.contDiff fun l x => G.isStraight x _ (h0 l)).continuous_det
  obtain ⟨ε, hε, h2⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK).exists_forall_le'
    h1.continuousOn fun z _ => G.isStraight z.2 _ (h0 z.1)
  refine ⟨min ε 1, lt_min hε one_pos, fun x c hc => ?_⟩
  by_cases hx : x ∈ K
  · obtain ⟨l, hl, rfl⟩ := intermediate_value_Icc zero_le_one
      Real.smoothTransition.continuous.continuousOn
      (by rwa [Real.smoothTransition.zero, Real.smoothTransition.one])
    exact (min_le_left _ _).trans (h2 (l, x) ⟨hl, hx⟩)
  · rw [h x hx, ← add_smul, sub_add_cancel, one_smul, Matrix.det_one]
    exact min_le_right _ _

/-- Matrices near those of a metric are joined to `1` by a straight line. -/
private theorem exists_isStraight :
    ∃ δ > 0, ∀ x A, (∀ i j, |A i j - G.toFun x i j| ≤ δ) → IsStraight A := by
  obtain ⟨ε, hε, h⟩ := G.exists_le_det
  let a : C(Matrix (Fin n) (Fin n) ℝ, C(Icc (0 : ℝ) 1, ℝ)) := ContinuousMap.curry
    ⟨fun p => ((1 - (p.2 : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) + (p.2 : ℝ) • p.1).det, by fun_prop⟩
  obtain ⟨δ, hδ, h'⟩ := G.exists_norm_sub_le a.continuous (half_pos hε)
  refine ⟨δ, hδ, fun x A hA c hc => ?_⟩
  have h1 := (abs_le.1 (((a A - a (G.toFun x)).norm_coe_le_norm ⟨c, hc⟩).trans (h' x A hA))).1
  have h2 := h x c hc
  have h3 : (a A - a (G.toFun x)) ⟨c, hc⟩ = ((1 - c) • (1 : Matrix (Fin n) (Fin n) ℝ) + c • A).det -
    ((1 - c) • (1 : Matrix (Fin n) (Fin n) ℝ) + c • G.toFun x).det := rfl
  rw [h3] at h1
  linarith

instance : LocallyPathConnectedSpace T.Metric := by
  refine locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.2 fun G u hu hG => ?_
  obtain ⟨s, hs, rfl⟩ := isOpen_induced_iff.1 hu
  obtain ⟨δ, hδ, h⟩ := G.exists_isStraight
  obtain ⟨r, hr, h'⟩ := Metric.isOpen_iff.1 hs _ hG
  filter_upwards [G.eventually_abs_sub_lt hδ,
    isEmbedding_entries.continuous.continuousAt.eventually (Metric.ball_mem_nhds G.entries hr)]
    with G' h1 h2
  refine (isEmbedding_entries.isInducing.joinedIn_image hG (h' h2)).1 (.of_segment_subset ?_)
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  rw [image_preimage_eq_range_inter]
  refine ⟨smul_add_smul_mem G G' hab fun x => h x _ fun i j => ?_, h' ?_⟩
  · obtain rfl : a = 1 - b := by linarith
    have h3 : ((1 - b) • G.toFun x + b • G'.toFun x) i j - G.toFun x i j =
        b * (G'.toFun x i j - G.toFun x i j) := by
      show (1 - b) * G.toFun x i j + b * G'.toFun x i j - _ = _
      ring
    rw [h3, abs_mul, abs_of_nonneg hb]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (h1 x i j).le
  · exact (convex_ball G.entries r) (Metric.mem_ball_self hr) h2 ha hb hab

end MetricFrame.Metric

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

namespace MetricBundle

variable {a : Matrix (Fin n) (Fin n) ℝ → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W} (ha : Continuous a)

/-- The operator of first order with the symbol `a G` for the metric `G`. -/
def metricOperator (F : MetricBundle T V) (ha : Continuous a) (G : T.Metric) :
    F.jets →L[ℝ] Lp W 2 T.volume :=
  fieldMulL T.volume _ (G.memLp ha T.volume) ∘L F.jetGradient

/-- The operators depend continuously on the metric. -/
theorem continuous_metricOperator (F : MetricBundle T V) : Continuous (F.metricOperator ha) :=
  (continuous_fieldMulL (fun G : T.Metric => G.memLp ha T.volume) fun G _ hε =>
    G.eventually_norm_sub_le ha hε).clm_comp continuous_const

/-- The operators for two metrics are equal far out. -/
theorem isSmallFarOut_metricOperator_sub (F : MetricBundle T V) {s : M → ℝ} (hs : Measurable s)
    (hs' : Continuous s) (G G' : T.Metric) :
    IsSmallFarOut hs (F.metricOperator ha G' - F.metricOperator ha G) := by
  obtain ⟨K, hK, h⟩ := G.exists_isCompact
  obtain ⟨K', hK', h'⟩ := G'.exists_isCompact
  have h1 (J : F.jets) : (F.metricOperator ha G' - F.metricOperator ha G) J =ᵐ[T.volume]
      fun x => (a (G'.toFun x) - a (G.toFun x)) (F.jetGradient J x) := by
    filter_upwards [coeFn_fieldMulL (G.memLp ha T.volume) (F.jetGradient J),
      coeFn_fieldMulL (G'.memLp ha T.volume) (F.jetGradient J),
      Lp.coeFn_sub (F.metricOperator ha G' J) (F.metricOperator ha G J)] with x h1 h2 h3
    exact h3.trans (congrArg₂ (· - ·) h2 h1)
  refine isSmallFarOut_of_isCompact hs hs' (hK.union hK') (fun J hJ => Lp.ext ?_) fun J => ?_
  · have h2 := MetricBundle.mem_supportedJets.1 hJ
    filter_upwards [h1 J, h2, Lp.coeFn_zero W 2 T.volume] with x h1 h2 h3
    rw [h1, h3]
    by_cases hx : x ∈ K ∪ K'
    · rw [(h2 (not_not.2 hx)).2, map_zero]
      rfl
    · rw [h x fun h => hx (.inl h), h' x fun h => hx (.inr h), sub_self]
      rfl
  · filter_upwards [h1 J] with x h1 hx
    rw [h1, h x fun h => hx (.inl h), h' x fun h => hx (.inr h), sub_self]
    rfl

end MetricBundle

end FurtherProofs.Orbifold
