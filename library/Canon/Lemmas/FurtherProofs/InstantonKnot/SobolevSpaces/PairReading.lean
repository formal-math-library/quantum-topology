/-
Paths of pairs of forms over a closed three-manifold as sections over the cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Field
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Spaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.TimeReading

/-!
# Paths of pairs as sections over the cylinder

A path of pairs of forms, after an exponential weight, is a section over the cylinder.  The
derivatives of its components in the charts are comparable to its covariant derivatives over compact
sets.

## Main definitions

* `FurtherProofs.InstantonKnot.Official.chartPair`,
  `FurtherProofs.InstantonKnot.Official.components`: from the components to the pair and back.

## Main results

* `FurtherProofs.InstantonKnot.Official.isSmooth_weightedPair`: it is smooth.
* `FurtherProofs.InstantonKnot.Official.exists_enorm_iteratedFDeriv_valueAt_le`,
  `FurtherProofs.InstantonKnot.Official.exists_orderSize_weightedPair_le`: the two estimates.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel
open InstantonFloer.Admissible (testSections valueAt)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- A field of linear maps that carries smooth sections to smooth functions is smooth in each
gauge. -/
theorem MetricBundle.contDiffOn_comp_turn_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {n : ℕ}
    {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (F : MetricBundle T V) (k : T.Index) {E' G : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {O : Set E'} (hO : IsOpen O) {φ : E' → M} (hφ : ContinuousOn φ O) {C : E' → V →ₗ[ℝ] G}
    (hC : ∀ u, F.IsSmooth u → ContDiffOn ℝ ∞ (fun y => C y (u (φ y))) O) :
    ContDiffOn ℝ ∞ (fun y => (C y ∘ₗ
      (F.turn k (φ y)).symm.toLinearEquiv.toLinearMap).toContinuousLinearMap)
        (O ∩ φ ⁻¹' T.source k) := by
  refine contDiffOn_clm_apply.2 fun v y hy => ?_
  obtain ⟨u, hu, h⟩ := F.exists_read_eventuallyEq hy.2 v
  refine (((hC u hu).contDiffAt (hO.mem_nhds hy.1)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(hφ.continuousAt (hO.mem_nhds hy.1)).eventually h] with z hz
  rw [← hz]
  exact congrArg (C z) ((F.turn k (φ z)).symm_apply_apply (u (φ z)))

namespace Official

attribute [local instance high] NormedAddCommGroup.toSeminormedAddCommGroup

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}

theorem contMDiffOn_chart (i : A.Index) :
    ContMDiffOn 𝓘(ℝ, Coord 3) I ∞ (A.chart i) (A.domain i) := fun y hy =>
  (A.contMDiffAt_chart i y hy (isFree_of_mem_domain hy)).contMDiffWithinAt

/-- A chart with a convex domain agrees near each compact set with a smooth map on all of space. -/
theorem exists_contMDiff_eq_chart {i : A.Index} (hA : Convex ℝ (A.domain i)) {C : Set (Coord 3)}
    (hC : IsCompact C) (hCi : C ⊆ A.domain i) (h0 : C.Nonempty) :
    ∃ θ : Coord 3 → M, ContMDiff 𝓘(ℝ, Coord 3) I ∞ θ ∧ ∀ y ∈ C, θ =ᶠ[𝓝 y] A.chart i := by
  obtain ⟨y₀, hy₀⟩ := h0
  obtain ⟨L, hL, hCL, hLi⟩ := exists_compact_between hC (A.isOpen_domain i) hCi
  obtain ⟨χ, hχ1, hχ0, hχ⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, Coord 3) (n := (⊤ : ℕ∞)) hC.isClosed hCL
  let κ (y : Coord 3) : Coord 3 := y₀ + χ y • (y - y₀)
  have hκ : ContDiff ℝ ∞ κ :=
    contDiff_const.add (χ.contMDiff.contDiff.smul (contDiff_id.sub contDiff_const))
  have hκi (y : Coord 3) : κ y ∈ A.domain i := by
    by_cases hy : y ∈ L
    · exact hA.add_smul_sub_mem (hCi hy₀) (hLi hy) (hχ y)
    · simpa [κ, hχ0 y hy] using hCi hy₀
  refine ⟨fun y => A.chart i (κ y), fun y => ((contMDiffOn_chart i).contMDiffAt
    ((A.isOpen_domain i).mem_nhds (hκi y))).comp y hκ.contMDiff.contMDiffAt, fun y hy => ?_⟩
  filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hy)] with z hz
  simp [κ, hz]

variable [IsManifold I ∞ M] [CompactSpace M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}

omit [IsManifold I ∞ M] [CompactSpace M] in
/-- The pair in the gauge of a chart with given components in this chart. -/
def chartPair (i : A.Index) (y : Coord 3) :
    End3 × (Fin 3 → End3) →ₗ[ℝ] pairsIn imaginary (valuesIn 3 imaginary) where
  toFun c := ⟨WithLp.toLp 2 (spinValue c.1, WithLp.toLp 2 fun j =>
    spinValue (∑ μ, column g i j y μ • c.2 μ)), spin_re _, fun _ => spin_re _⟩
  map_add' c d := Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext (map_add spinCLM _ _) <|
    PiLp.ext fun j => by simp [← spinCLM_apply, Finset.sum_add_distrib]
  map_smul' r c := Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext (map_smul spinCLM _ _) <|
    PiLp.ext fun j => by simp [← spinCLM_apply, Finset.smul_sum, smul_comm r]

omit [IsManifold I ∞ M] [CompactSpace M] in
theorem contDiffOn_chartPair (i : A.Index) :
    ContDiffOn ℝ ∞ (fun y => (chartPair g i y).toContinuousLinearMap) (A.domain i) := by
  refine contDiffOn_clm_apply.2 fun c => ?_
  have h : ContDiffOn ℝ ∞ (fun y => (chartPair g i y c).1) (A.domain i) :=
    (WithLp.contDiff_toLp (n := ∞)).comp_contDiffOn (contDiffOn_const.prodMk
      ((PiLp.contDiff_toLp (n := ∞)).comp_contDiffOn (contDiffOn_pi.2 fun j =>
        spinCLM.contDiff.comp_contDiffOn (ContDiffOn.sum fun μ _ =>
          ((contDiffOn_euclidean.1 (contDiffOn_column g i j)) μ).smul contDiffOn_const))))
  have h' := (pairsIn imaginary (valuesIn 3 imaginary)).orthogonalProjectionOnto.contDiff (n := ∞)
  exact (h'.comp_contDiffOn h).congr fun y _ =>
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _).symm

/-- A pair in the gauge of a chart. -/
theorem read_toPair (hB : P.IsConnection B) {u : FramePair A} (hu : u ∈ pairForms P)
    {k : (frameCover (I := I) g ho hA).Index} {p : M} (hp : p ∈ A.chart k.1 '' A.domain k.1) :
    (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.read k (toPair (I := I) g ho hA u) p =
      chartPair g k.1 (inv A k.1 p) (u.1 k.1 (inv A k.1 p), u.2 k.1 (inv A k.1 p)) :=
  Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext
    (read_toSection (I := I) g ho hA hB hu.1 hp).self_of_nhds
      (PiLp.ext fun j => read_toForm (I := I) g ho hA hB hu.2 hp j)

variable (P) in
/-- The components in a chart of a pair at a point of it. -/
def components (i : A.Index) (y : Coord 3) :
    pairsIn imaginary (valuesIn 3 imaginary) →ₗ[ℝ] End3 × (Fin 3 → End3) where
  toFun v := (skewOf (chartTurn (I := I) g ho hA P i (A.chart i y) v.1.fst), fun μ =>
    skewOf (chartTurn (I := I) g ho hA P i (A.chart i y) (vectorValue (I := I) g ho hA v.1.snd
      (A.chart i y) (coordField A i μ (A.chart i y)))))
  map_add' v w := by
    refine Prod.ext ?_ (funext fun μ => ?_)
    · simp
    · simp [vectorValue, Finset.sum_add_distrib]
  map_smul' c v := by
    refine Prod.ext ?_ (funext fun μ => ?_)
    · simp
    · simp [vectorValue, Finset.smul_sum, smul_comm c]

theorem components_toPair (hB : P.IsConnection B) {u : FramePair A} (hu : u ∈ pairForms P)
    {i : A.Index} {y : Coord 3} (hy : y ∈ A.domain i) :
    components (I := I) g ho hA P i y (toPair (I := I) g ho hA u (A.chart i y)) =
      (u.1 i y, u.2 i y) :=
  Prod.ext ((if_pos hy).symm.trans (congrFun (congrFun (ofSection_toSection g ho hA hu.1) i) y))
    (funext fun μ => (if_pos hy).symm.trans
      (congrFun (congrFun (congrFun (ofForm_toForm g ho hA hB hu.2) i) y) μ))

/-- The components of a smooth section are smooth. -/
theorem contDiffOn_components (hB : P.IsConnection B)
    {u : M → pairsIn imaginary (valuesIn 3 imaginary)}
    (hu : (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.IsSmooth u) (i : A.Index) :
    ContDiffOn ℝ ∞ (fun y => components (I := I) g ho hA P i y (u (A.chart i y))) (A.domain i) := by
  have h := QuaternionBundle.isSmooth_imaginaryPairs.1 hu
  exact (((isZeroForm_ofSection g ho hA hB h.1).1 i).prodMk (contDiffOn_pi.2 fun μ =>
    (isOneForm_ofForm g ho hA hB h.2).1 i μ)).congr fun y hy =>
      Prod.ext (if_pos hy).symm (funext fun μ => (if_pos hy).symm)

section Gauge

variable [T2Space M] (hB : P.IsConnection B) (i : A.Index) (k : (frameCover (I := I) g ho hA).Index)

omit [T2Space M] in
theorem isOpen_domain_inter : IsOpen (A.domain i ∩ A.chart i ⁻¹' (A.chart k.1 '' A.domain k.1)) :=
  (contMDiffOn_chart (I := I) i).continuousOn.isOpen_inter_preimage (A.isOpen_domain i)
    ((frameCover (I := I) g ho hA).isOpen_source k)

/-- The components in a chart of the pair with a given value in a gauge. -/
def gaugeComponents (y : Coord 3) :
    pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] End3 × (Fin 3 → End3) :=
  (components (I := I) g ho hA P i y ∘ₗ
    ((quaternionBundle (I := I) g ho hA hB).imaginaryPairs.turn k
      (A.chart i y)).symm.toLinearEquiv.toLinearMap).toContinuousLinearMap

theorem contDiffOn_gaugeComponents : ContDiffOn ℝ ∞ (gaugeComponents (I := I) g ho hA hB i k)
    (A.domain i ∩ A.chart i ⁻¹' (A.chart k.1 '' A.domain k.1)) :=
  (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.contDiffOn_comp_turn_symm k
    (A.isOpen_domain i) (contMDiffOn_chart i).continuousOn
      fun _ hu => contDiffOn_components g ho hA hB hu i

variable {w : ℝ × M → pairsIn imaginary (valuesIn 3 imaginary)}

omit [T2Space M] in
theorem gaugeComponents_read (t : ℝ) (y : Coord 3) : gaugeComponents (I := I) g ho hA hB i k y
    ((quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.read k w (t, A.chart i y)) =
      components (I := I) g ho hA P i y (w (t, A.chart i y)) :=
  congrArg (components (I := I) g ho hA P i y) (((quaternionBundle (I := I) g ho hA
    hB).imaginaryPairs.turn k (A.chart i y)).symm_apply_apply _)

variable (hw : (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.IsSmooth w)
include hw

omit [T2Space M] in
/-- A section over the cylinder in a gauge and a chart. -/
theorem contDiffOn_read_chart : ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 =>
    (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.read k w (q.1, A.chart i q.2))
      (univ ×ˢ (A.domain i ∩ A.chart i ⁻¹' (A.chart k.1 '' A.domain k.1))) := fun q hq => by
  set F := (quaternionBundle (I := I) g ho hA hB).imaginaryPairs
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × Coord 3) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × Coord 3 => (q.1, A.chart i q.2)) q :=
    contDiffAt_fst.contMDiffAt.prodMk (((contMDiffOn_chart i).contMDiffAt
      ((A.isOpen_domain i).mem_nhds hq.2.1)).comp q contDiffAt_snd.contMDiffAt)
  have h2 : (q.1, A.chart i q.2) ∈
      (frameCover (I := I) g ho hA).toMetricFrame.cylinder.source k := hq.2.2
  exact (ContMDiffAt.comp q (g := F.cylinder.read k w) (hw.contMDiffAt h2)
    h1).contDiffAt.contDiffWithinAt

/-- The components of a smooth section over the cylinder are smooth. -/
theorem contDiffOn_components_path : ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 =>
    components (I := I) g ho hA P i q.2 (w (q.1, A.chart i q.2))) (univ ×ˢ A.domain i) := by
  refine fun q hq => ContDiffAt.contDiffWithinAt ?_
  obtain ⟨k, hk⟩ := (frameCover (I := I) g ho hA).exists_mem_source (A.chart i q.2)
  have hO := (isOpen_domain_inter g ho hA i k).mem_nhds ⟨hq.2, hk⟩
  refine ((ContDiffAt.comp q ((contDiffOn_gaugeComponents g ho hA hB i k).contDiffAt hO)
    contDiffAt_snd).clm_apply ((contDiffOn_read_chart g ho hA hB i k hw).contDiffAt
      (prod_mem_nhds univ_mem hO))).congr_of_eventuallyEq (.of_forall fun q => ?_)
  exact (gaugeComponents_read g ho hA hB i k q.1 q.2).symm

end Gauge

section Path

variable {φ : ℝ → FramePair A} (hφ : φ ∈ testSections P) {ε : ℝ} (hB : P.IsConnection B)
include hφ

/-- A path of pairs in the gauge of a chart. -/
theorem read_weightedPair {k : (frameCover (I := I) g ho hA).Index}
    {q : ℝ × M} (hq : q.2 ∈ A.chart k.1 '' A.domain k.1) :
    (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.read k
      (weightedPair (I := I) g ho hA ε φ) q = chartPair g k.1 (inv A k.1 q.2)
        (Real.exp (ε * q.1) • valueAt φ k.1 (q.1, inv A k.1 q.2)) :=
  (((quaternionBundle (I := I) g ho hA hB).imaginaryPairs.turn k q.2).map_smul _ _).trans
    ((congrArg (Real.exp (ε * q.1) • ·) (read_toPair g ho hA hB (hφ.1 q.1) hq)).trans
      (map_smul _ _ _).symm)

/-- **A smooth path of pairs is a smooth section over the cylinder.** -/
theorem isSmooth_weightedPair :
    (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.IsSmooth
      (weightedPair (I := I) g ho hA ε φ) := by
  rintro k ⟨t, x⟩ hx
  have hx : x ∈ A.chart k.1 '' A.domain k.1 := hx
  have hs := (wholeSection (I := I) (hA k.1)).contMDiffOn_toFun.contMDiffAt
    ((wholeSection (hA k.1)).isOpen_baseSet.mem_nhds hx)
  have hd := (A.isOpen_domain k.1).mem_nhds (inv_spec hx).1
  have h : ContDiffAt ℝ ∞ (fun q : ℝ × Coord 3 => (chartPair g k.1 q.2).toContinuousLinearMap
      (Real.exp (ε * q.1) • valueAt φ k.1 q)) (t, inv A k.1 x) :=
    (ContDiffAt.comp (t, inv A k.1 x) (g := fun y => (chartPair g k.1 y).toContinuousLinearMap)
      ((contDiffOn_chartPair g k.1).contDiffAt hd) contDiffAt_snd).clm_apply
        ((contDiffOn_weighted (hφ.2.1 k.1)).contDiffAt (prod_mem_nhds univ_mem hd))
  refine ((h.contMDiffAt.comp (t, x) (contMDiffAt_fst.prodMk_space (hs.comp (t, x)
    contMDiffAt_snd))).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [continuousAt_snd.preimage_mem_nhds
    ((wholeSection (I := I) (hA k.1)).isOpen_baseSet.mem_nhds hx)] with q hq
  exact read_weightedPair g ho hA hφ hB hq

end Path

section Bounds

variable [I.Boundaryless] (hB : P.IsConnection B) {C : Set (Coord 3)} (hC : IsCompact C)
include hC

/-- **The derivatives of the components** are bounded by the covariant derivatives. -/
theorem exists_enorm_iteratedFDeriv_valueAt_le [T2Space M] {i : A.Index} (hCi : C ⊆ A.domain i)
    (m : ℕ) : ∃ K : ℝ≥0, ∀ ε, ∀ φ ∈ testSections P, ∀ t, ∀ y ∈ C, ∀ l ≤ m,
      ‖iteratedFDeriv ℝ l (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt φ i q) (t, y)‖ₑ ≤
        K * (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.orderSize m
          (weightedPair (I := I) g ho hA ε φ) (t, A.chart i y) := by
  set F := (quaternionBundle (I := I) g ho hA hB).imaginaryPairs
  refine hC.induction_on (p := fun C => ∃ K : ℝ≥0, ∀ ε, ∀ φ ∈ testSections P, ∀ t, ∀ y ∈ C, ∀ l ≤ m,
    ‖iteratedFDeriv ℝ l (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt φ i q) (t, y)‖ₑ ≤
      K * F.cylinder.orderSize m (weightedPair (I := I) g ho hA ε φ) (t, A.chart i y))
    ⟨0, by simp⟩ (fun L L' h ⟨K, hK⟩ => ⟨K, fun ε φ hφ t y hy => hK ε φ hφ t y (h hy)⟩)
    (fun L L' ⟨K, hK⟩ ⟨K', hK'⟩ => ⟨max K K', fun ε φ hφ t y hy l hl => ?_⟩) fun y₀ hy₀ => ?_
  · rcases hy with hy | hy
    · exact (hK ε φ hφ t y hy l hl).trans (mul_le_mul' (mod_cast le_max_left K K') le_rfl)
    · exact (hK' ε φ hφ t y hy l hl).trans (mul_le_mul' (mod_cast le_max_right K K') le_rfl)
  obtain ⟨k, hk⟩ := (frameCover (I := I) g ho hA).exists_mem_source (A.chart i y₀)
  have hO := isOpen_domain_inter (I := I) g ho hA i k
  obtain ⟨N, hN, hy₀N, hNO⟩ := exists_compact_subset hO ⟨hCi hy₀, hk⟩
  obtain ⟨θ, hθ, hθN⟩ := exists_contMDiff_eq_chart (I := I) (hA i) hN (hNO.trans inter_subset_left)
    ⟨y₀, interior_subset hy₀N⟩
  obtain ⟨K, hK⟩ := F.exists_enorm_iteratedFDeriv_cylinder_le (k := k) hθ hN (fun y hy => by
    rw [mem_preimage, (hθN y hy).self_of_nhds]
    exact (hNO hy).2) m
  obtain ⟨K', hK'⟩ := exists_enorm_iteratedFDeriv_snd_le hO
    (contDiffOn_gaugeComponents g ho hA hB i k) hNO hN m
  refine ⟨N, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hy₀N), K' * K,
    fun ε φ hφ t y hy l hl => ?_⟩
  set w := weightedPair (I := I) g ho hA ε φ
  have hw : F.cylinder.IsSmooth w := isSmooth_weightedPair (I := I) g ho hA hφ hB
  have h1 := hK' _ (contDiffOn_read_chart g ho hA hB i k hw) t y hy _ (fun l hl => by
    have e : (fun q : ℝ × Coord 3 => F.cylinder.read k w (q.1, θ q.2)) =ᶠ[𝓝 (t, y)]
        fun q => F.cylinder.read k w (q.1, A.chart i q.2) := by
      filter_upwards [continuousAt_snd.eventually (hθN y hy)] with q hq
      rw [hq]
    exact (congrArg _ (e.iteratedFDeriv ℝ l).eq_of_nhds).ge.trans (hK _ hw t y hy l hl)) l hl
  have e : (fun q : ℝ × Coord 3 => gaugeComponents (I := I) g ho hA hB i k q.2
      (F.cylinder.read k w (q.1, A.chart i q.2))) =ᶠ[𝓝 (t, y)]
        fun q => Real.exp (ε * q.1) • valueAt φ i q := by
    filter_upwards [(isOpen_univ.prod hO).mem_nhds ⟨mem_univ t, hNO hy⟩] with q hq
    exact (gaugeComponents_read g ho hA hB i k q.1 q.2).trans ((map_smul _ _ _).trans
      (congrArg _ (components_toPair g ho hA hB (hφ.1 q.1) hq.2.1)))
  rw [(e.iteratedFDeriv ℝ l).eq_of_nhds, (hθN y hy).self_of_nhds] at h1
  rwa [ENNReal.coe_mul, mul_assoc]

omit [I.Boundaryless] hC in
/-- The chart carries its orthonormal frame to that of the gauge. -/
theorem mfderiv_chart_column {k : (frameCover (I := I) g ho hA).Index} {y : Coord 3}
    (hy : y ∈ A.domain k.1) (i : Fin 3) :
    mfderiv 𝓘(ℝ, Coord 3) I (A.chart k.1) y (column g k.1 i y) =
      (frameCover (I := I) g ho hA).toMetricFrame.gauge k i (A.chart k.1 y) := by
  have hp : A.chart k.1 y ∈ A.chart k.1 '' A.domain k.1 := ⟨y, hy, rfl⟩
  obtain ⟨L, hL, hL'⟩ := exists_equiv_coordinates (I := I) (hA k.1) hp
  have h1 := hL' (column g k.1 i y)
  have h2 := chartFrame_eq (I := I) g L hL i
  rw [inv_chart (injOn_chart (hA k.1) fun x hx => isFree_of_mem_domain hx) hy] at h1 h2
  exact h1.symm.trans (h2.symm.trans ((frameCover (I := I) g ho hA).frame_eq_sum hp i))

/-- **The covariant derivatives** are bounded by the derivatives of the components. -/
theorem exists_orderSize_weightedPair_le (k : (frameCover (I := I) g ho hA).Index)
    (hCk : C ⊆ A.domain k.1) (m : ℕ) : ∃ K : ℝ≥0, ∀ ε, ∀ φ ∈ testSections P, ∀ t, ∀ y ∈ C,
      (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.cylinder.orderSize m
        (weightedPair (I := I) g ho hA ε φ) (t, A.chart k.1 y) ≤ K * ∑ l ∈ Finset.range (m + 1),
          ‖iteratedFDeriv ℝ l (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt φ k.1 q)
            (t, y)‖ₑ := by
  set F := (quaternionBundle (I := I) g ho hA hB).imaginaryPairs
  obtain rfl | h0 := C.eq_empty_or_nonempty
  · exact ⟨0, by simp⟩
  obtain ⟨θ, hθ, hθC⟩ := exists_contMDiff_eq_chart (I := I) (hA k.1) hC hCk h0
  have hk : C ⊆ θ ⁻¹' (frameCover (I := I) g ho hA).toMetricFrame.source k := fun y hy => by
    rw [mem_preimage, (hθC y hy).self_of_nhds]
    exact mem_image_of_mem _ (hCk hy)
  have hO := A.isOpen_domain k.1
  obtain ⟨K, hK⟩ := F.exists_orderSize_cylinder_le (k := k) hθ hC hk (w := column g k.1)
    (fun y hy i => (contDiffOn_column g k.1 i).contDiffAt (hO.mem_nhds (hCk hy))) (fun y hy => by
      filter_upwards [(hθC y hy).eventuallyEq_nhds, hO.mem_nhds (hCk hy)] with z hz hzk i
      rw [hz.mfderiv_eq, hz.self_of_nhds]
      exact mfderiv_chart_column g ho hA hzk i) m
  obtain ⟨K', hK'⟩ := exists_enorm_iteratedFDeriv_snd_le hO (contDiffOn_chartPair g k.1) hCk hC m
  refine ⟨K * ((m + 1 : ℕ) * K'), fun ε φ hφ t y hy => ?_⟩
  have h1 := hK _ (isSmooth_weightedPair (I := I) g ho hA hφ (ε := ε) hB) t y hy
  rw [(hθC y hy).self_of_nhds] at h1
  refine h1.trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  set S := ∑ l ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ l
    (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt φ k.1 q) (t, y)‖ₑ
  have h2 := hK' _ (contDiffOn_weighted (ε := ε) (hφ.2.1 k.1)) t y hy S fun l hl =>
    Finset.single_le_sum (f := fun l => ‖iteratedFDeriv ℝ l
      (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt φ k.1 q) (t, y)‖ₑ) (fun _ _ => zero_le)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hl))
  have e : (fun q : ℝ × Coord 3 =>
      F.cylinder.read k (weightedPair (I := I) g ho hA ε φ) (q.1, θ q.2)) =ᶠ[𝓝 (t, y)]
        fun q => (chartPair g k.1 q.2).toContinuousLinearMap
          (Real.exp (ε * q.1) • valueAt φ k.1 q) := by
    filter_upwards [continuousAt_snd.eventually (hθC y hy),
      continuousAt_snd.preimage_mem_nhds (hO.mem_nhds (hCk hy))] with q hq hqk
    rw [hq, read_weightedPair g ho hA hφ hB ⟨q.2, hqk, rfl⟩,
      inv_chart (injOn_chart (hA k.1) fun x hx => isFree_of_mem_domain hx) hqk]
    rfl
  refine mul_le_mul' le_rfl ((Finset.sum_le_card_nsmul _ _ (K' * S) fun l hl => ?_).trans_eq ?_)
  · rw [(e.iteratedFDeriv ℝ l).eq_of_nhds]
    exact h2 l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
  · rw [Finset.card_range, nsmul_eq_mul, ENNReal.coe_mul, ENNReal.coe_natCast, mul_assoc]

end Bounds

end Official

end FurtherProofs.InstantonKnot
