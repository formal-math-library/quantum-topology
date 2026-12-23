/-
Paths of connections on a bifold bundle with exponential limits.
-/
import Canon.InstantonFloer.Admissible.Orientation.PathOperators
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Sections
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Paths
import Canon.Lemmas.InstantonFloer.Admissible.ConstantEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Linear

/-!
# Paths between connections

The index of the linearised equation is taken along smooth paths of connections which tend
exponentially to their ends: gradient lines, and paths which are constant at both ends.

## Main definition

* `IsPathBetween P α β C`: the path `C` of connections of `P` tends exponentially to `α` and `β`.

## Main results

* `IsPathBetween.carriedForm`: isomorphisms of bundles carry such paths.
* `exists_isConstantAtEnds`: paths which are constant at both ends.
* `exists_norm_toForm_le`: forms which are exponentially small in the charts.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open GaugeAnalysis.TwistedOrientation GaugeAnalysis.WebProductCylinder
open InstantonFloer.Admissible FarTopology.Excision.ParallelFrame

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

section Charts

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}

/-- The smooth path `C` of connections of `P` tends exponentially to `α` and to `β`. -/
structure IsPathBetween (P : BifoldBundle A) (α β : FrameOneForm A) (C : ℝ → FrameOneForm A) :
    Prop where
  isConnection (t : ℝ) : P.IsConnection (C t)
  contDiffOn (i : A.Index) (μ : Fin 3) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => C q.1 i q.2 μ) (univ ×ˢ A.domain i)
  left : IsExpSmall (Iic 0) fun t => ((0 : FrameZeroForm A), C t - α)
  right : IsExpSmall (Ici 0) fun t => ((0 : FrameZeroForm A), C t - β)

variable {P Q : BifoldBundle A} {α β : FrameOneForm A} {C : ℝ → FrameOneForm A} {w : Set M}

/-- A gradient line is a path between its ends. -/
theorem isPathBetween_of_isFlowLine {g : BifoldMetric A} {π : Perturbation A univ w}
    {L : SpinLift P (univ \ (∅ ∪ w))} (h : IsFlowLine g π L α β C) : IsPathBetween P α β C :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Exponential smallness in terms of bounds. -/
theorem isExpSmall_iff {T : Set ℝ} {u : FramePairPath A} :
    IsExpSmall T u ↔ ∃ δ > 0, HasPairBounds T (fun t => Real.exp (-δ * |t|)) u := by
  simp only [IsExpSmall, hasPairBounds_iff fun t _ => (Real.exp_pos _).le]

/-- The difference of two carried connections. -/
theorem carriedForm_sub_carriedForm {τ : FrameZeroForm A} {B B' : FrameOneForm A}
    (hB : P.IsConnection B) (hB' : P.IsConnection B') (i : A.Index) (x : Coord 3) (μ : Fin 3) :
    (carriedForm τ B - carriedForm τ B') i x μ = τ i x * (B - B') i x μ * star (τ i x) := by
  by_cases hx : x ∈ A.domain i
  · simp [carriedForm, hx, mul_sub, sub_mul]
  · simp [carriedForm, hx, hB.2.1 i x hx, hB'.2.1 i x hx]

/-- The difference of a smooth path of connections and a connection is smooth. -/
theorem contDiffOn_sub {B : FrameOneForm A} (hB : P.IsConnection B) (i : A.Index) (μ : Fin 3)
    (h : ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => C q.1 i q.2 μ) (univ ×ˢ A.domain i)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => (C q.1 - B) i q.2 μ) (univ ×ˢ A.domain i) :=
  h.sub ((hB.1 i μ).comp contDiffOn_snd fun _ hq => hq.2)

/-- **Isomorphisms of bundles carry paths of connections.** -/
theorem IsPathBetween.carriedForm (h : IsPathBetween P α β C) (hα : P.IsConnection α)
    (hβ : P.IsConnection β) {τ : FrameZeroForm A} (hτ : P.IsBundleIso Q τ) :
    IsPathBetween Q (carriedForm τ α) (carriedForm τ β) fun t => carriedForm τ (C t) := by
  have h1 {B : FrameOneForm A} (hB : P.IsConnection B) (i : A.Index) (μ : Fin 3) :=
    bounds_conj (A.isOpen_domain i) (hτ.1 i) (contDiffOn_sub hB i μ (h.contDiffOn i μ))
  have h2 {B : FrameOneForm A} (hB : P.IsConnection B) {T : Set ℝ}
      (hT : IsExpSmall T fun t => ((0 : FrameZeroForm A), C t - B)) : IsExpSmall T fun t =>
        ((0 : FrameZeroForm A), Marking.carriedForm τ (C t) - Marking.carriedForm τ B) := by
    obtain ⟨δ, hδ, h3⟩ := isExpSmall_iff.1 hT
    refine isExpSmall_iff.2 ⟨δ, hδ, fun i => ⟨hasBounds_zero, fun μ => ?_⟩⟩
    simp only [carriedForm_sub_carriedForm (h.isConnection _) hB]
    exact (h1 hB i μ).2 _ _ ((h3 i).2 μ)
  refine ⟨fun t => isConnection_carriedForm hτ (h.isConnection t), fun i μ => ?_, h2 hα h.left,
    h2 hβ h.right⟩
  have h3 := (h1 hα i μ).1.add
    (((isConnection_carriedForm hτ hα).1 i μ).comp contDiffOn_snd fun _ hq => hq.2)
  refine h3.congr fun q _ => ?_
  have h4 := carriedForm_sub_carriedForm (τ := τ) (h.isConnection q.1) hα i q.2 μ
  exact (eq_add_of_sub_eq h4)

/-- A function which vanishes on an open set of times has every bound there and on a compact set. -/
theorem hasBounds_of_eq_zero {D : Set (Coord 3)} (hD : IsOpen D) {F : ℝ × Coord 3 → End3}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ D)) {O K : Set ℝ} (hO : IsOpen O) (hK : IsCompact K)
    (h : ∀ t ∈ O, ∀ x, F (t, x) = 0) {e : ℝ → ℝ} (he : Continuous e) (he0 : ∀ t, 0 < e t) :
    HasBounds D (O ∪ K) e F := by
  intro C hC hCD k
  have hU : IsOpen ((univ : Set ℝ) ×ˢ D) := isOpen_univ.prod hD
  have h1 : ContinuousOn (iteratedFDeriv ℝ k F) (univ ×ˢ D) :=
    (hF.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
      hU.uniqueDiffOn).congr fun p hp => (iteratedFDerivWithin_of_isOpen k hU hp).symm
  obtain ⟨c, hc⟩ := (hK.prod hC).exists_bound_of_continuousOn (f := fun p => iteratedFDeriv ℝ k F p)
    (h1.mono (prod_mono (subset_univ K) hCD))
  obtain ⟨d, hd⟩ := hK.exists_bound_of_continuousOn (f := fun t => (e t)⁻¹)
    (he.inv₀ fun t => (he0 t).ne').continuousOn
  refine ⟨|c| * |d|, by positivity, fun t ht x hx => ?_⟩
  rcases ht with ht | ht
  · have h2 : F =ᶠ[𝓝 (t, x)] fun _ => 0 := by
      filter_upwards [(hO.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩] with p hp
        using h p.1 hp.1 p.2
    rw [(h2.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    have := (he0 t).le
    positivity
  · refine ((hc (t, x) ⟨ht, hx⟩).trans (le_abs_self c)).trans ?_
    rw [mul_assoc]
    refine le_mul_of_one_le_right (abs_nonneg c) ?_
    have h2 := (le_abs_self _).trans ((hd t ht).trans (le_abs_self d))
    rwa [inv_le_iff_one_le_mul₀ (he0 t)] at h2

/-- A path which is constant at both ends tends exponentially to its ends. -/
theorem isPathBetween_of_isConstantAtEnds (hC : ∀ t, P.IsConnection (C t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => C q.1 i q.2 μ) (univ ×ˢ A.domain i))
    (h : IsConstantAtEnds C α β) : IsPathBetween P α β C := by
  have hα : P.IsConnection α := h.1 0 le_rfl ▸ hC 0
  have hβ : P.IsConnection β := h.2 1 le_rfl ▸ hC 1
  have he : Continuous fun t : ℝ => Real.exp (-1 * |t|) := by fun_prop
  refine ⟨hC, hs, isExpSmall_iff.2 ⟨1, one_pos, fun i => ⟨hasBounds_zero, fun μ => ?_⟩⟩,
    isExpSmall_iff.2 ⟨1, one_pos, fun i => ⟨hasBounds_zero, fun μ => ?_⟩⟩⟩
  · rw [← Iio_union_right]
    refine hasBounds_of_eq_zero (A.isOpen_domain i) (contDiffOn_sub hα i μ (hs i μ)) isOpen_Iio
      isCompact_singleton (fun t ht x => ?_) he fun t => Real.exp_pos _
    simp [h.1 t (le_of_lt ht)]
  · rw [← Icc_union_Ioi_eq_Ici (zero_le_one' ℝ), union_comm]
    refine hasBounds_of_eq_zero (A.isOpen_domain i) (contDiffOn_sub hβ i μ (hs i μ)) isOpen_Ioi
      isCompact_Icc (fun t ht x => ?_) he fun t => Real.exp_pos _
    simp [h.2 t (le_of_lt ht)]

/-- Any two connections of a bundle are joined by a smooth path which is constant at both ends. -/
theorem exists_isConstantAtEnds (hα : P.IsConnection α) (hβ : P.IsConnection β) :
    ∃ C : ℝ → FrameOneForm A, (∀ t, P.IsConnection (C t)) ∧
      (∀ i μ, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => C q.1 i q.2 μ) (univ ×ˢ A.domain i)) ∧
        IsConstantAtEnds C α β := by
  refine ⟨fun t => α + Real.smoothTransition t • (β - α), fun t =>
    GaugeAnalysis.isConnection_add hα (GaugeAnalysis.isOneForm_smul _ (isOneForm_sub hβ hα)), fun i μ => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · have h1 {B : FrameOneForm A} (hB : P.IsConnection B) :
        ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => B i q.2 μ) (univ ×ˢ A.domain i) :=
      (hB.1 i μ).comp contDiffOn_snd fun _ hq => hq.2
    exact (h1 hα).add ((Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn.smul
      ((h1 hβ).sub (h1 hα)))
  · beta_reduce
    rw [Real.smoothTransition.zero_of_nonpos ht]
    exact (congrArg (α + ·) (zero_smul ℝ (β - α))).trans (add_zero α)
  · beta_reduce
    rw [Real.smoothTransition.one_of_one_le ht, one_smul, add_sub_cancel]

end Charts

section Sections

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}

/-- **Forms which are exponentially small in the charts** are so as sections. -/
private theorem exists_norm_toForm_le (hB : P.IsConnection B) {T : Set ℝ} {b : ℝ → FrameOneForm A}
    (hb : ∀ t, P.IsOneForm (b t)) (h : IsExpSmall T fun t => ((0 : FrameZeroForm A), b t)) :
    ∃ K, ∃ δ > 0, ∀ t ∈ T, ∀ p,
      ‖toForm (I := I) g ho hA (b t) p‖ ≤ K * Real.exp (-δ * |t|) := by
  obtain ⟨δ, hδ, h⟩ := isExpSmall_iff.1 h
  suffices h1 : ∃ K : ℝ, ∀ t ∈ T, ∀ p ∈ univ,
      ‖toForm (I := I) g ho hA (b t) p‖ ≤ K * Real.exp (-δ * |t|) from
    h1.imp fun K hK => ⟨δ, hδ, fun t ht p => hK t ht p (mem_univ p)⟩
  refine isCompact_univ.induction_on (p := fun s => ∃ K : ℝ, ∀ t ∈ T, ∀ p ∈ s,
      ‖toForm (I := I) g ho hA (b t) p‖ ≤ K * Real.exp (-δ * |t|)) ⟨0, by simp⟩
    (fun s s' hs => Exists.imp fun K hK t ht p hp => hK t ht p (hs hp)) ?_ fun p _ => ?_
  · rintro s s' ⟨K, hK⟩ ⟨K', hK'⟩
    refine ⟨max K K', fun t ht p hp => ?_⟩
    have h2 := (Real.exp_pos (-δ * |t|)).le
    exact hp.elim (fun hp => (hK t ht p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h2))
      fun hp => (hK' t ht p hp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h2)
  · set k := (frameCover (I := I) g ho hA).first p
    have hk : p ∈ A.chart k.1 '' A.domain k.1 := mem_baseChart (I := I) g ho hA p
    obtain ⟨C, hC, hxC, hCD⟩ := exists_compact_subset (A.isOpen_domain k.1) (inv_spec hk).1
    choose c hc0 hc using fun μ => (h k.1).2 μ C hC hCD 0
    choose d hd using fun (i μ : Fin 3) => hC.exists_bound_of_continuousOn
      (((contDiffOn_euclidean.1 (contDiffOn_column g k.1 i)) μ).continuousOn.mono hCD)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds ((A.isOpen_image k.1 _ isOpen_interior
      (interior_subset.trans hCD)).mem_nhds ⟨_, hxC, (inv_spec hk).2⟩),
      ∑ i, ‖spinCLM‖ * ∑ μ, |d i μ| * c μ, ?_⟩
    rintro t ht _ ⟨y, hy, rfl⟩
    have hyD := hCD (interior_subset hy)
    have h1 : inv A k.1 (A.chart k.1 y) = y :=
      inv_chart (injOn_chart (hA k.1) fun x hx => isFree_of_mem_domain hx) hyD
    have h2 := ((quaternionBundle (I := I) g ho hA hB).forms.turn k (A.chart k.1 y)).norm_map
      (toForm (I := I) g ho hA (b t) (A.chart k.1 y))
    rw [← h2, Finset.sum_mul, PiLp.norm_eq_of_L2]
    refine (Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ => norm_nonneg _,
      Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _⟩).trans
        (Finset.sum_le_sum fun i _ => ?_)
    have h3 := read_toForm (I := I) g ho hA hB (hb t) ⟨y, hyD, rfl⟩ i
    rw [h1] at h3
    refine (congrArg norm h3).trans_le ((spinCLM.le_opNorm _).trans ?_)
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_))
      (norm_nonneg _)
    rw [norm_smul, mul_assoc]
    have h4 := hc μ t ht y (interior_subset hy)
    rw [norm_iteratedFDeriv_zero] at h4
    exact mul_le_mul ((hd i μ y (interior_subset hy)).trans (le_abs_self _)) h4 (norm_nonneg _)
      (abs_nonneg _)

end Sections

end FurtherProofs.InstantonKnot.Official
