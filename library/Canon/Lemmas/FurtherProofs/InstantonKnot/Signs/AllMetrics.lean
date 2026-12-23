/-
All Riemannian metrics which are a given one off a compact set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Stretch
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Embedding
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FarOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingClasses
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Operators for all metrics

The Riemannian metrics which only change a given one on a compact set form a contractible space.  An
operator of first order whose symbol depends on the metric moves with it, and does not change at the
ends.  So coherent signs of such operators exist for all metrics at once.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.Metric T`: the metrics which are `T` off a compact set.
* `FurtherProofs.InstantonKnot.MetricBundle.metricOperator F ha G`: the operator with the symbol
  `a` for the metric `G`.

## Main results

* `FurtherProofs.InstantonKnot.AreEndCuts.hasEnds_isMoving`: operators with limits at the ends
  for all parameters.
* `FurtherProofs.InstantonKnot.MetricBundle.continuous_metricOperator`: the operators depend
  continuously on the metric.
* `FurtherProofs.InstantonKnot.MetricBundle.isSmallFarOut_metricOperator_sub`: the operators for
  two metrics are equal far out.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

section Ends

variable {ι κ Z : Type*} [TopologicalSpace Z] {l : Filter ι} [l.NeBot] {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {E₀ F₀ : κ → Type*} [∀ k, NormedAddCommGroup (E₀ k)]
  [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, NormedAddCommGroup (F₀ k)] [∀ k, NormedSpace ℝ (F₀ k)]
  [DecidableEq κ] [Fintype κ]
  {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)}
  {Y : ∀ k, ι → ι → Pieces (E₀ k) (F₀ k) (E₀ k × E₀ k) (F₀ k × F₀ k)} {𝓛 : κ → Type*}
  {𝒟₀ : ∀ k, 𝓛 k → 𝓛 k → Set (E₀ k →L[ℝ] F₀ k)} {K : ∀ k, 𝓛 k → E₀ k →L[ℝ] F₀ k}
  {D : Z → E →L[ℝ] F} {z₀ : Z} {x₀ : ∀ k, 𝓛 k} {T : E →L[ℝ] F}

/-- **One operator with limits at the ends gives them for all parameters** if it stays a Fredholm
operator when it is changed off the ends. -/
theorem AreEndCuts.hasEnds_isMoving (hP : AreEndCuts l P Y)
    (h₀ : ∀ k, HasCylinder l (P k) (Y k) (K k) (𝒟₀ k)) (hD : Continuous D)
    (hD' : ∀ z z' k, IsSplitting l (P k) (fun _ => D z' - D z) ((D z' - D z).prodMap 0))
    (hT : T ∈ endClass l P (D z₀) fun k => K k (x₀ k))
    (hf : ∀ z, (T + (D z - D z₀)).IsFredholm) :
    (∀ z, HasEnds l P Y (fun x => endClass l P (D z) fun k => K k (x k)) 𝒟₀) ∧
      ∀ x : ∀ k, 𝓛 k, IsMoving D fun z => endClass l P (D z) fun k => K k (x k) := by
  have h1 (z : Z) : ∃ (p q : ℕ) (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)),
      corner S ∈ endClass l P (D z) (fun k => K k (x₀ k)) ∧ S.IsInvertible := by
    obtain ⟨p, q, S, hS, hi⟩ := exists_corner_eq (hf z)
    refine ⟨p, q, S, hS ▸ ⟨hT.1.mono fun a ha => ?_, fun k => ?_⟩, hi⟩
    · rwa [add_sub_assoc, sub_sub_cancel_left, ← sub_eq_add_neg]
    · have h2 := (hT.2 k).add (hD' z₀ z k)
      have h3 : T.prodMap (K k (x₀ k)) + (D z - D z₀).prodMap 0 =
          (T + (D z - D z₀)).prodMap (K k (x₀ k)) :=
        ContinuousLinearMap.ext fun v => Prod.ext rfl (add_zero _)
      rwa [h3] at h2
  refine ⟨fun z => ?_, hP.isMoving h₀ hD hD' fun z => ⟨x₀, h1 z⟩⟩
  obtain ⟨p, q, S, hS, hi⟩ := h1 z
  exact hP.hasEnds h₀ hS hi

end Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- The Riemannian metrics which are equal to the metric `T` off a compact set. -/
structure MetricFrame.Metric (T : MetricFrame I M n) extends T.Stretch where
  posDef (x : M) : (toFun x).PosDef
  exists_isCompact : ∃ K : Set M, IsCompact K ∧ ∀ x ∉ K, toFun x = 1

namespace MetricFrame.Metric

variable (G : T.Metric)

/-- The entries of the difference to the first metric. -/
private def entries : lp (fun _ : M × Fin n × Fin n => ℝ) ∞ :=
  ⟨fun p => G.toFun p.1 p.2.1 p.2.2 - (1 : Matrix (Fin n) (Fin n) ℝ) p.2.1 p.2.2, by
    obtain ⟨K, hK, h⟩ := G.exists_isCompact
    obtain ⟨C, hC⟩ := G.exists_abs_le hK
    refine memℓp_infty ⟨max C 0 + 1, forall_mem_range.2 fun ⟨x, i, j⟩ => ?_⟩
    have hC0 : 0 ≤ max C 0 := le_max_right _ _
    by_cases hx : x ∈ K
    · refine (norm_sub_le _ _).trans (add_le_add ((hC x hx i j).trans (le_max_left _ _)) ?_)
      rw [Matrix.one_apply]
      split_ifs <;> simp
    · rw [h x hx, sub_self, norm_zero]
      positivity⟩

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

variable (T) in
private theorem convex_range : Convex ℝ (range (entries (T := T))) := by
  rintro _ ⟨G, rfl⟩ _ ⟨G', rfl⟩ a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  refine ⟨⟨Stretch.line G.toStretch G'.toStretch G.posDef G'.posDef ⟨b, hb, by linarith⟩, fun x =>
    convex_posDef n (G.posDef x) (G'.posDef x) ha hb hab, ?_⟩, Subtype.ext (funext fun p => ?_)⟩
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
  have := (convex_range T).contractibleSpace ⟨_, mem_range_self 1⟩
  isEmbedding_entries.toHomeomorph.contractibleSpace

instance : LocallyPathConnectedSpace T.Metric :=
  have := (convex_range T).locallyPathConnectedSpace
  isEmbedding_entries.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace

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
theorem _root_.FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.continuous_metric
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {G : Λ → T.Metric}
    (hG : IsSmoothFamily fun l => (G l).toStretch) {K : Set M} (hK : IsCompact K)
    (h : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) : Continuous G := by
  refine continuous_of_eventually fun l ε hε => ?_
  filter_upwards [hG.eventually_abs_sub_le hK l hε] with l' h' x i j
  by_cases hx : x ∈ K
  · exact h' x hx i j
  · rw [h l' x hx, h l x hx, sub_self, abs_zero]
    exact hε.le

private theorem exists_abs_le : ∃ C : ℝ, ∀ x i j, |G.toFun x i j| ≤ C := by
  obtain ⟨K, hK, h⟩ := G.exists_isCompact
  obtain ⟨C, hC⟩ := Stretch.exists_abs_le G.toStretch hK
  refine ⟨max C 1, fun x i j => ?_⟩
  by_cases hx : x ∈ K
  · exact (hC x hx i j).trans (le_max_left _ _)
  · rw [h x hx, Matrix.one_apply]
    split_ifs <;> simp

variable {X : Type*} [NormedAddCommGroup X] {a : Matrix (Fin n) (Fin n) ℝ → X}

/-- Continuous functions of the matrices of near metrics are near. -/
theorem eventually_norm_sub_le (ha : Continuous a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ G' : T.Metric in 𝓝 G, ∀ x, ‖a (G'.toFun x) - a (G.toFun x)‖ ≤ ε := by
  obtain ⟨C, hC⟩ := G.exists_abs_le
  let b (f : Fin n → Fin n → ℝ) : X := a (.of f)
  have hb : Continuous b := ha.comp continuous_id
  have h1 := (isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n =>
    isCompact_Icc (a := -(C + 1)) (b := C + 1)).uniformContinuousOn_of_continuous hb.continuousOn
  obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuousOn_iff_le.1 h1 ε hε
  filter_upwards [G.eventually_abs_sub_lt (lt_min hδ one_pos)] with G' h x
  have h3 (i j) : |G'.toFun x i j - G.toFun x i j| ≤ δ := ((h x i j).trans_le (min_le_left _ _)).le
  rw [← dist_eq_norm]
  refine h2 (G'.toFun x) (fun i _ j _ => abs_le.1 ?_) (G.toFun x) (fun i _ j _ => abs_le.1 ?_) ?_
  · have h4 := abs_add_le (G'.toFun x i j - G.toFun x i j) (G.toFun x i j)
    rw [sub_add_cancel] at h4
    linarith [hC x i j, (h x i j).trans_le (min_le_right _ _)]
  · exact (hC x i j).trans (by linarith)
  · exact (dist_pi_le_iff hδ.le).2 fun i => (dist_pi_le_iff hδ.le).2 fun j => h3 i j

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

end MetricFrame.Metric

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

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

end FurtherProofs.InstantonKnot
