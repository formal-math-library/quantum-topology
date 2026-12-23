/-
Open sets of an orbifold which are products of an interval and compact slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.ProductTime
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Moves
import Canon.Lemmas.FurtherProofs.Orbifold.Partition

/-!
# Products of an interval and compact slices

An end or a neck of an orbifold is a product of an interval and compact slices.  All that the
equations on it need is the time: a function without critical points which is proper over the
interval.  Functions of the time with compact support in the interval are smooth on the orbifold.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.IsProduct T t N J`: the function `t` is the time of such a
  product.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isSmooth_of_isClosed`: sections extended by zero.
* `FurtherProofs.Orbifold.MetricFrame.IsProduct.contMDiff_indicator`: functions of the time.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- A section which is smooth on an open set and vanishes outside a closed subset is smooth. -/
theorem MetricBundle.isSmooth_of_isClosed [I.Boundaryless] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {v : X → V} {K : Set X}
    (hK : IsClosed K) (hv : ∀ x ∈ K, F.IsSmoothAt v x) (h0 : ∀ x ∉ K, v x = 0) : F.IsSmooth v :=
  InstantonKnot.MetricBundle.isSmooth_of_isClosed (hK.preimage continuous_proj)
    (fun _ hy => isSmoothAt_proj.1 (hv _ hy)) fun _ hy => h0 _ hy

/-- A function is continuous on an open set of the orbifold if it is so on the manifold over it. -/
theorem OrbifoldSpace.continuousOn_of_comp_proj {Y : Type*} [TopologicalSpace Y] {t : X → Y}
    {N : Set X} (hN : IsOpen N) (ht : ContinuousOn (t ∘ (proj : Cover I X → X)) (proj ⁻¹' N)) :
    ContinuousOn t N := fun x hx => by
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨y, rfl⟩ : ∃ y : Cover I X, proj y = x := ⟨lift x, proj_lift x⟩
  rw [ContinuousAt, ← map_proj_nhds, Filter.tendsto_map'_iff]
  exact ht.continuousAt ((hN.preimage continuous_proj).mem_nhds hx)

/-- The open set `N` is a product of the open interval `J`, in which the time `t` varies, with
compact slices: the time has no critical points, and the part between two times is compact. -/
structure MetricFrame.IsProduct (T : MetricFrame I X n) (t : X → ℝ) (N : Set X) (J : Set ℝ) :
    Prop where
  isOpen : IsOpen N
  contMDiffOn : ContMDiffOn I 𝓘(ℝ) ∞ (t ∘ (proj : Cover I X → X)) (proj ⁻¹' N)
  exists_ne_zero (x : X) : x ∈ N → ∃ i, T.frameDeriv i t x ≠ 0
  isOpen_times : IsOpen J
  ordConnected : J.OrdConnected
  mapsTo : MapsTo t N J
  isCompact_inter (K : Set ℝ) : IsCompact K → K ⊆ J → IsCompact (N ∩ t ⁻¹' K)

namespace MetricFrame.IsProduct

variable {t : X → ℝ} {N : Set X} {J : Set ℝ} (h : T.IsProduct t N J)

include h

theorem continuousOn : ContinuousOn t N :=
  continuousOn_of_comp_proj h.isOpen h.contMDiffOn.continuousOn

/-- A function of the time, extended by zero. -/
theorem contMDiff_indicator [T2Space X] {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hJ : tsupport χ ⊆ J) : IsSmoothFunction I (N.indicator fun x => χ (t x)) ∧
    HasCompactSupport (N.indicator fun x => χ (t x)) ∧
    tsupport (N.indicator fun x => χ (t x)) ⊆ N ∩ t ⁻¹' tsupport χ := by
  have hK := h.isCompact_inter _ hc hJ
  have h0 : ∀ x ∉ N ∩ t ⁻¹' tsupport χ, N.indicator (fun x => χ (t x)) x = 0 := fun x hx => by
    by_cases hxN : x ∈ N
    · rw [indicator_of_mem hxN]
      exact image_eq_zero_of_notMem_tsupport fun h' => hx ⟨hxN, h'⟩
    · exact indicator_of_notMem hxN _
  refine ⟨fun y => ?_, .intro hK h0,
    closure_minimal (Function.support_subset_iff'.2 h0) hK.isClosed⟩
  by_cases hy : proj y ∈ N ∩ t ⁻¹' tsupport χ
  · have hN := (h.isOpen.preimage continuous_proj).mem_nhds hy.1
    refine ((hχ.contMDiff.contMDiffAt (x := t (proj y))).comp y
      (h.contMDiffOn.contMDiffAt hN)).congr_of_eventuallyEq ?_
    filter_upwards [hN] with z hz using indicator_of_mem (s := N) hz fun x => χ (t x)
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(hK.isClosed.preimage continuous_proj).isOpen_compl.mem_nhds hy] with z hz
      using h0 _ hz

end MetricFrame.IsProduct

end FurtherProofs.Orbifold
