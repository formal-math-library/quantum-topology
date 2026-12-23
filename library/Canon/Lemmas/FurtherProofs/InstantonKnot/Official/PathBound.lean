/-
Bounds for the covariant derivatives of a path of connections with limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.WeightedField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TimeIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.FlowLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PathBetween

/-!
# Bounds for paths of connections with limits

A section over the cylinder, whose readings in the charts are bounded with all derivatives for all
times, has bounded covariant derivatives of each order.  This applies to the difference of a path of
connections, which approaches a connection at both ends, and a fixed connection.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_orderSize_cylinder_le`: sections over the cylinder.
* `FurtherProofs.InstantonKnot.Official.IsPathBetween.exists_orderSize_le`: paths of connections.
-/

open scoped Manifold ContDiff Topology Quaternion NNReal
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

section Cylinder

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] {A : BifoldAtlas n I M (∅ : Set M)}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {V : Type}
  [NormedAddCommGroup V]

/-- The frame of the cylinder over a chart: the direction of the line and the frame of the chart. -/
def cylinderColumn (i : A.Index) (j : Fin (n + 1)) (y : Coord n) : ℝ × Coord n :=
  Fin.cons (α := fun _ => ℝ × Coord n) (1, 0) (fun j => (0, column g i j y)) j

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] in
theorem contDiffOn_cylinderColumn (i : A.Index) (j : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (cylinderColumn g i j) (A.domain i) :=
  Fin.cases contDiffOn_const (fun j => contDiffOn_const.prodMk (contDiffOn_column g i j)) j

/-- The derivatives of a function of the time and a point of a chart along the frame. -/
def columnDeriv [NormedSpace ℝ V] (i : A.Index) (j : Fin (n + 1)) (f : ℝ × Coord n → V)
    (z : ℝ × Coord n) : V :=
  fderiv ℝ f z (cylinderColumn g i j z.2)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] in
/-- The derivatives of a function which is bounded with all derivatives. -/
theorem isWeightedOn_columnDeriv [NormedSpace ℝ V] {i : A.Index} {f : ℝ × Coord n → V}
    (h : IsWeightedOn (fun _ => 1) (A.domain i) f) (j : Fin (n + 1)) :
    IsWeightedOn (fun _ => 1) (A.domain i) (columnDeriv g i j f) := by
  have h1 : IsWeightedOn (fun _ => 1) (A.domain i) (fderiv ℝ f) :=
    ⟨h.1.fderiv_of_isOpen (isOpen_univ.prod (A.isOpen_domain i)) (by simp),
      fun K hK hKU N => (h.2 K hK hKU (N + 1)).fderiv⟩
  exact h1.transfer (A.isOpen_domain i) (fun _ => zero_le_one) (A.isOpen_domain i) contDiffOn_id
    (mapsTo_id _) ((ContinuousLinearMap.id ℝ (ℝ × Coord n →L[ℝ] V)).flip.contDiff.comp_contDiffOn
      (contDiffOn_cylinderColumn g i j))

/-- The derivatives of a translated function along the frame of the cylinder. -/
theorem frameDeriv_gaugeFrame_cylinder [NormedSpace ℝ V]
    (k : (frameCover (I := I) g ho hA).toMetricFrame.Index) (j : Fin (n + 1)) {f : ℝ × Coord n → V}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ A.domain k.1)) (s : ℝ)
    (x : (frameCover (I := I) g ho hA).toMetricFrame.cylinder.piece k) :
    frameDeriv ((frameCover (I := I) g ho hA).toMetricFrame.cylinder.gaugeFrame k) j
        (fun y => f (y.1.1 + s, inv A k.1 y.1.2)) x =
      columnDeriv g k.1 j f (x.1.1 + s, inv A k.1 x.1.2) := by
  have hx : x.1.2 ∈ A.chart k.1 '' A.domain k.1 := x.2
  have h1 : MDifferentiableAt I 𝓘(ℝ, Coord n) (inv A k.1) x.1.2 :=
    ((wholeSection (hA k.1)).contMDiffOn_toFun.contMDiffAt
      ((wholeSection (hA k.1)).isOpen_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have h2 : DifferentiableAt ℝ f (x.1.1 + s, inv A k.1 x.1.2) :=
    (hf.contDiffAt ((isOpen_univ.prod (A.isOpen_domain k.1)).mem_nhds
      ⟨mem_univ _, (inv_spec hx).1⟩)).differentiableAt (by simp)
  have h3 : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V)
      (fun q : ℝ × M => f (q.1 + s, inv A k.1 q.2)) x.1 :=
    h2.mdifferentiableAt.comp x.1 ((mdifferentiableAt_fst.add mdifferentiableAt_const).prodMk_space
      (h1.comp x.1 mdifferentiableAt_snd))
  have e : (frameCover (I := I) g ho hA).toMetricFrame.cylinder.turn k x.1 =
    cylinderTurn ((frameCover (I := I) g ho hA).turn k x.1.2) := rfl
  refine ((frameCover (I := I) g ho hA).toMetricFrame.cylinder.frameDeriv_gaugeFrame k h3 j).trans
    (Fin.cases ?_ (fun j => ?_) j)
  · rw [Fin.sum_univ_succ, e, cylinderTurn_zero_zero, one_smul]
    simp only [cylinderTurn_zero_succ, zero_smul, Finset.sum_const_zero, add_zero]
    have h4 : HasDerivAt (fun t => (t + s, inv A k.1 x.1.2)) ((1, 0) : ℝ × Coord n) x.1.1 :=
      ((hasDerivAt_id x.1.1).add_const s).prodMk (hasDerivAt_const _ _)
    exact (frameDeriv_cylinderFrame_zero h3).trans (h2.hasFDerivAt.comp_hasDerivAt x.1.1 h4).deriv
  · rw [Fin.sum_univ_succ, e, cylinderTurn_succ_zero, zero_smul, zero_add]
    simp only [cylinderTurn_succ_succ]
    have h4 := (h2.hasFDerivAt.comp (inv A k.1 x.1.2)
      (hasFDerivAt_prodMk_right (x.1.1 + s) (inv A k.1 x.1.2))).hasMFDerivAt.comp x.1.2
        h1.hasMFDerivAt
    have h5 (i : Fin n) := frameDeriv_cylinderFrame_succ
      (e := (frameCover (I := I) g ho hA).toMetricFrame.frame) h3 i
    have h6 := congrArg (mfderiv I 𝓘(ℝ, V) (fun y => f (x.1.1 + s, inv A k.1 y)) x.1.2)
      ((frameCover (I := I) g ho hA).frame_eq_sum hx j)
    rw [map_sum] at h6
    refine (Finset.sum_congr rfl fun i _ => (congrArg _ (h5 i)).trans (map_smul _ _ _).symm).trans
      (h6.symm.trans ((congrArg (fun L : E →L[ℝ] V => L _) h4.mfderiv).trans ?_))
    exact congrArg (fun v => fderiv ℝ f (x.1.1 + s, inv A k.1 x.1.2) (0, v))
      (coordinates_chartFrame g (hA k.1) hx j)

/-- The derivatives of all orders of a translated function along the frame of the cylinder. -/
theorem foldr_frameDeriv_cylinder [NormedSpace ℝ V]
    (k : (frameCover (I := I) g ho hA).toMetricFrame.Index) {f : ℝ × Coord n → V}
    (hf : IsWeightedOn (fun _ => 1) (A.domain k.1) f) (s : ℝ) (l : List (Fin (n + 1))) :
    IsWeightedOn (fun _ => 1) (A.domain k.1) (l.foldr (columnDeriv g k.1) f) ∧
      l.foldr (frameDeriv ((frameCover (I := I) g ho hA).toMetricFrame.cylinder.gaugeFrame k))
        (fun y => f (y.1.1 + s, inv A k.1 y.1.2)) =
          fun y => l.foldr (columnDeriv g k.1) f (y.1.1 + s, inv A k.1 y.1.2) := by
  induction l with
  | nil => exact ⟨hf, rfl⟩
  | cons j l ih =>
    refine ⟨isWeightedOn_columnDeriv g ih.1 j, ?_⟩
    rw [List.foldr_cons, ih.2]
    exact funext fun x => frameDeriv_gaugeFrame_cylinder g ho hA k j ih.1.1 s x

/-- **Sections over the cylinder** whose readings in the charts are bounded with all derivatives
have bounded covariant derivatives of each order. -/
theorem exists_orderSize_cylinder_le [T2Space M] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F : MetricBundle (frameCover (I := I) g ho hA).toMetricFrame V} {u : ℝ × M → V}
    (hu : F.cylinder.IsSmooth u)
    {f : (frameCover (I := I) g ho hA).toMetricFrame.Index → ℝ × Coord n → V}
    (hf : ∀ k, IsWeightedOn (fun _ => 1) (A.domain k.1) (f k))
    (e : ∀ k t, ∀ x ∈ A.chart k.1 '' A.domain k.1, F.turn k x (u (t, x)) = f k (t, inv A k.1 x))
    (m : ℕ) : ∃ K : ℝ≥0, ∀ p, F.cylinder.orderSize m u p ≤ K := by
  suffices h : ∃ K : ℝ≥0, ∀ t, ∀ x ∈ (univ : Set M), F.cylinder.orderSize m u (t, x) ≤ K from
    h.imp fun K hK p => hK p.1 p.2 (mem_univ _)
  refine isCompact_univ.induction_on (p := fun s => ∃ K : ℝ≥0, ∀ t, ∀ x ∈ s,
    F.cylinder.orderSize m u (t, x) ≤ K) ⟨0, by simp⟩ (fun s s' h ⟨K, hK⟩ => ⟨K, fun t x hx =>
      hK t x (h hx)⟩) (fun s s' ⟨K, hK⟩ ⟨K', hK'⟩ => ⟨max K K', ?_⟩) fun x _ => ?_
  · rintro t x (hx | hx)
    · exact (hK t x hx).trans (by exact_mod_cast le_max_left K K')
    · exact (hK' t x hx).trans (by exact_mod_cast le_max_right K K')
  · have hx := mem_baseChart (I := I) g ho hA x
    set k := (frameCover (I := I) g ho hA).first x
    obtain ⟨L, hL, hxL, hLk⟩ := exists_compact_subset
      (A.isOpen_image k.1 _ (A.isOpen_domain k.1) Subset.rfl) hx
    have hL' : IsCompact ((↑) ⁻¹' (({0} : Set ℝ) ×ˢ L) :
        Set ((frameCover (I := I) g ho hA).toMetricFrame.cylinder.piece k)) := by
      refine (Topology.IsInducing.subtypeVal.isCompact_preimage_iff ?_).2
        (isCompact_singleton.prod hL)
      exact fun p hp => ⟨⟨p, hLk hp.2⟩, rfl⟩
    obtain ⟨C, hC⟩ := F.cylinder.exists_orderSize_le_of_read hL' m
    have hK : IsCompact (inv A k.1 '' L) :=
      hL.image_of_continuousOn ((wholeSection (hA k.1)).contMDiffOn_toFun.continuousOn.mono hLk)
    have hb (l : List (Fin (n + 1))) : ∃ D : ℝ≥0, ∀ t, ∀ y ∈ L,
        ‖l.foldr (columnDeriv g k.1) (f k) (t, inv A k.1 y)‖ₑ ≤ D := by
      obtain ⟨D, hD⟩ := ((foldr_frameDeriv_cylinder g ho hA k (hf k) 0 l).1.2 _ hK
        (image_subset_iff.2 fun y hy => (inv_spec (hLk hy)).1) 0).exists_norm_le
      refine ⟨D.toNNReal, fun t y hy => ?_⟩
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal
        ((hD (t, inv A k.1 y) ⟨mem_univ _, y, hy, rfl⟩).trans_eq (mul_one D))
    choose D hD using hb
    obtain ⟨B, hB⟩ := ((List.finite_length_le (Fin (n + 1)) m).image D).bddAbove
    refine ⟨L, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hxL), C * B,
      fun t y hy => ?_⟩
    have h1 := hC _ (hu.comp_add t) ⟨(0, y), hLk hy⟩ ⟨rfl, hy⟩ B fun l hl => ?_
    · rwa [MetricBundle.orderSize_comp_add hu, zero_add, ← ENNReal.coe_mul] at h1
    · have h2 : (fun z : (frameCover (I := I) g ho hA).toMetricFrame.cylinder.piece k =>
          F.cylinder.read k (fun p => u (p.1 + t, p.2)) z) =
            fun z => f k (z.1.1 + t, inv A k.1 z.1.2) := funext fun z => e k _ _ z.2
      rw [h2, (foldr_frameDeriv_cylinder g ho hA k (hf k) t l).2]
      exact (hD l _ y hy).trans (ENNReal.coe_le_coe.2 (hB (mem_image_of_mem D hl)))

end Cylinder

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} {B α β γ : FrameOneForm A} {C : ℝ → FrameOneForm A}

/-- A path of connections has bounded derivatives at the times at which it approaches one. -/
private theorem derivBoundOn_sub (hB : P.IsConnection B) (hγ : P.IsConnection γ) {i : A.Index}
    {μ : Fin 3}
    (hC : ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => C q.1 i q.2 μ) (univ ×ˢ A.domain i)) {S : Set ℝ}
    (h : IsExpSmall S fun t => ((0 : FrameZeroForm A), C t - γ)) {K : Set (Coord 3)}
    (hK : IsCompact K) (hKU : K ⊆ A.domain i) (N : ℕ) :
    DerivBoundOn N (fun _ => 1) (fun z : ℝ × Coord 3 => (C z.1 - B) i z.2 μ) (S ×ˢ K) := by
  obtain ⟨δ, hδ, h⟩ := h
  have hO := isOpen_univ (X := ℝ).prod (A.isOpen_domain i)
  have hs {γ : FrameOneForm A} (hγ : P.IsConnection γ) :
      ContDiffOn ℝ ∞ (fun z : ℝ × Coord 3 => γ i z.2 μ) (univ ×ˢ A.domain i) :=
    (hγ.1 i μ).comp contDiffOn_snd fun _ hq => hq.2
  have h1 : DerivBoundOn N (fun _ => 1) (fun z : ℝ × Coord 3 => C z.1 i z.2 μ - γ i z.2 μ)
      (S ×ˢ K) := ⟨fun k _ => by
    obtain ⟨c, hc⟩ := h i K hK hKU k
    exact ⟨|c|, fun z hz => ((hc z.1 hz.1 z.2 hz.2).2 μ).trans (mul_le_mul (le_abs_self c)
      (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg z.1])) (Real.exp_pos _).le (abs_nonneg c))⟩⟩
  have h2 : DerivBoundOn N (fun _ => 1) (fun z : ℝ × Coord 3 => γ i z.2 μ - B i z.2 μ) (S ×ˢ K) :=
    .of_invariant hO ((hs hγ).sub (hs hB)) (isCompact_singleton.prod hK)
      (prod_mono (subset_univ {0}) hKU) fun z hz => ⟨(z.1, 0), by simpa using hz.2, by simp⟩
  exact (DerivBoundOn.add hO (prod_mono (subset_univ S) hKU) (hC.sub (hs hγ))
    ((hs hγ).sub (hs hB)) h1 h2).congr_eventuallyEq fun _ _ => .of_forall fun z =>
      (sub_add_sub_cancel _ (γ i z.2 μ) _).symm

variable [IsManifold I ∞ M] [CompactSpace M] [T2Space M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) (hB : P.IsConnection B)

/-- **Bounded covariant derivatives** of a path of connections with limits. -/
theorem IsPathBetween.exists_orderSize_le (hα : P.IsConnection α) (hβ : P.IsConnection β)
    (h : IsPathBetween P α β C) (m : ℕ) :
    ∃ K : ℝ≥0, ∀ p : ℝ × M, (quaternionBundle (I := I) g ho hA hB).forms.cylinder.orderSize m
      (fun p => toForm (I := I) g ho hA (C p.1 - B) p.2) p ≤ K := by
  have h1 (i : A.Index) (μ : Fin 3) : IsWeightedOn (fun _ => 1) (A.domain i)
      fun z : ℝ × Coord 3 => (C z.1 - B) i z.2 μ := by
    refine ⟨contDiffOn_sub hB i μ (h.contDiffOn i μ), fun K hK hKU N => ⟨fun k hk => ?_⟩⟩
    obtain ⟨c, hc⟩ :=
      (derivBoundOn_sub hB hα (h.contDiffOn i μ) h.left hK hKU N).exists_bound k hk
    obtain ⟨d, hd⟩ :=
      (derivBoundOn_sub hB hβ (h.contDiffOn i μ) h.right hK hKU N).exists_bound k hk
    refine ⟨max c d, fun z hz => ?_⟩
    rcases le_total z.1 0 with ht | ht
    · exact (hc z ⟨ht, hz.2⟩).trans (by gcongr; exact le_max_left c d)
    · exact (hd z ⟨ht, hz.2⟩).trans (by gcongr; exact le_max_right c d)
  let K (j : Fin 3) : End3 →L[ℝ] PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℍ[ℝ]).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.single ℝ _ j ∘L spinCLM
  refine exists_orderSize_cylinder_le g ho hA
    (isConnectionPath_toForm g ho hA hB h.isConnection h.contDiffOn).isSmooth (f := fun k z =>
      ∑ μ, (∑ j, column g k.1 j z.2 μ • K j) ((C z.1 - B) k.1 z.2 μ)) (fun k => .sum
        (A.isOpen_domain _) fun μ _ => (h1 k.1 μ).transfer (A.isOpen_domain _)
          (fun _ => zero_le_one) (A.isOpen_domain _) contDiffOn_id (mapsTo_id _)
            (L := fun y => ∑ j, column g k.1 j y μ • K j) (ContDiffOn.sum fun j _ =>
              ((contDiffOn_euclidean.1 (contDiffOn_column g k.1 j)) μ).smul contDiffOn_const))
      (fun k t x hx => PiLp.ext fun j => ?_) m
  refine (read_toForm g ho hA hB (isOneForm_sub (h.isConnection t) hB) hx j).trans ?_
  simp [K, ← spinCLM_apply, Pi.single_apply]

end FurtherProofs.InstantonKnot.Official
