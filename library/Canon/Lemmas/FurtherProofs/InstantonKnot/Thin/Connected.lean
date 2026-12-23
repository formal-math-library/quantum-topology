/-
Thin sets do not separate.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Sections

/-!
# The complement of a thin set

Taking a thin set out of a connected open subset of a Riemannian manifold leaves a connected set: a
function which is constant on both sides of the thin set is smooth.

## Main result

* `FurtherProofs.InstantonKnot.IsThin.isPreconnected_diff`: thin sets do not separate.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace E] [BorelSpace E]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {n : ℕ} {T : MetricFrame I M n} {S O : Set M}

/-- If two disjoint open sets fill an open set up to a thin set, then near each point of the open
set one of them fills it up to the thin set. -/
private theorem IsThin.mem_nhds_or_mem_nhds (hS : IsThin T S) (hO : IsOpen O) {A B : Set M}
    (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B) (h : O \ S ⊆ A ∪ B) {x : M} (hx : x ∈ O) :
    A ∪ S ∈ 𝓝 x ∨ B ∪ S ∈ 𝓝 x := by
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (hO.mem_nhds hx)
  have hχs := (MetricBundle.isSmooth_trivial (T := T)).2 χ.contMDiff
  have hu (y : M) (hy : y ∉ S) : A.indicator χ =ᶠ[𝓝 y] χ ∨ A.indicator χ =ᶠ[𝓝 y] 0 := by
    by_cases hyO : y ∈ O
    · refine (h ⟨hyO, hy⟩).imp (fun hyA => ?_) fun hyB => ?_
      · filter_upwards [hA.mem_nhds hyA] with z hz using indicator_of_mem hz _
      · filter_upwards [hB.mem_nhds hyB] with z hz
          using indicator_of_notMem (fun h' => hAB.notMem_of_mem_left h' hz) _
    · right
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h' => hyO (hχ h')] with z hz
      exact indicator_apply_eq_zero.2 fun _ => image_eq_zero_of_notMem_tsupport hz
  have hb (m : ℕ) (K : Set M) (hK : IsCompact K) : ∃ C : NNReal, ∀ y ∈ K, y ∉ S →
      (MetricBundle.trivial T ℝ).orderSize m (A.indicator χ) y ≤ C := by
    obtain ⟨C, hC⟩ := hχs.exists_orderSize_le_of_isCompact hK m
    refine ⟨C, fun z hzK hz => ?_⟩
    rcases hu z hz with h' | h'
    · rw [MetricBundle.orderSize_congr_of_eventuallyEq m h']
      exact hC z hzK
    · rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport m
        (notMem_tsupport_iff_eventuallyEq.2 h')]
      exact zero_le
  obtain ⟨v, hv, hvu⟩ := hS.exists_isSmooth_of_orderSize (fun y hy => (hu y hy).elim
    (hχs.isSmoothAt y).congr_of_eventuallyEq
    (MetricBundle.isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq) hb
  have hvc := (MetricBundle.isSmooth_trivial.1 hv).continuous.continuousAt (x := x)
  rcases lt_or_ge 0 (v x) with h0 | h0
  · left
    filter_upwards [hvc.eventually (lt_mem_nhds h0)] with y hy
    by_contra! hyA
    rw [mem_union, not_or] at hyA
    rw [hvu y hyA.2, indicator_of_notMem hyA.1] at hy
    exact hy.false
  · right
    filter_upwards [hvc.eventually (gt_mem_nhds (h0.trans_lt one_pos)), hO.mem_nhds hx,
      χ.eventuallyEq_one] with y hy hyO hy1
    by_contra! hyB
    rw [mem_union, not_or] at hyB
    rw [hvu y hyB.2, indicator_of_mem ((h ⟨hyO, hyB.2⟩).resolve_right hyB.1), hy1] at hy
    exact hy.false

/-- **Thin sets do not separate** connected open sets. -/
theorem IsThin.isPreconnected_diff (hS : IsThin T S) (hO : IsOpen O) (hc : IsPreconnected O) :
    IsPreconnected (O \ S) := by
  rintro U V hU hV hUV ⟨a, ha, haU⟩ ⟨b, hb, hbV⟩
  by_contra! h
  have hOS : IsOpen (O \ S) := hO.sdiff hS.isClosed
  obtain ⟨x, -, hx⟩ := hc (interior (O \ S ∩ U ∪ S)) (interior (O \ S ∩ V ∪ S)) isOpen_interior
    isOpen_interior (fun x hx => by
      simp only [mem_union, mem_interior_iff_mem_nhds]
      refine hS.mem_nhds_or_mem_nhds hO (hOS.inter hU) (hOS.inter hV) ?_ ?_ hx
      · rw [disjoint_iff_inter_eq_empty, ← inter_inter_distrib_left, h]
      · rw [← inter_union_distrib_left]
        exact subset_inter subset_rfl hUV)
    ⟨a, ha.1, interior_maximal subset_union_left (hOS.inter hU) ⟨ha, haU⟩⟩
    ⟨b, hb.1, interior_maximal subset_union_left (hOS.inter hV) ⟨hb, hbV⟩⟩
  obtain ⟨y, ⟨hy, hy'⟩, hyS⟩ := hS.dense_compl.inter_open_nonempty _
    (isOpen_interior.inter isOpen_interior) ⟨x, hx⟩
  have h1 := (interior_subset hy).resolve_right hyS
  exact h.subset ⟨h1.1, h1.2, ((interior_subset hy').resolve_right hyS).2⟩

end FurtherProofs.InstantonKnot
