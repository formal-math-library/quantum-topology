/-
Open sets which are products of an interval and compact slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt

/-!
# Products of an interval and compact slices

An end or a neck of a manifold is a product of an interval and compact slices.  All that the
equations on it need is the time: a function without critical points which is proper over the
interval.  Functions of the time with compact support in the interval are smooth on the manifold.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.IsProduct T t N J`: the function `t` is the time of
  such a product.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isSmooth_of_isClosed`: sections extended by zero.
* `FurtherProofs.InstantonKnot.MetricFrame.IsProduct.contMDiff_indicator`: functions of the time.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {v : M → V}

/-- A section which is smooth on an open set and vanishes outside a closed subset is smooth. -/
theorem MetricBundle.isSmooth_of_isClosed {K : Set M} (hK : IsClosed K)
    (hv : ∀ x ∈ K, F.IsSmoothAt v x) (h0 : ∀ x ∉ K, v x = 0) : F.IsSmooth v :=
  isSmooth_iff.2 fun x => by
    by_cases hx : x ∈ K
    · exact hv x hx
    · refine (isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy using h0 y hy

/-- The open set `N` is a product of the open interval `J`, in which the time `t` varies, with
compact slices: the time has no critical points, and the part between two times is compact. -/
structure MetricFrame.IsProduct (T : MetricFrame I M n) (t : M → ℝ) (N : Set M) (J : Set ℝ) :
    Prop where
  isOpen : IsOpen N
  contMDiffOn : ContMDiffOn I 𝓘(ℝ) ∞ t N
  exists_ne_zero (x : M) : x ∈ N → ∃ i, frameDeriv T.frame i t x ≠ 0
  isOpen_times : IsOpen J
  ordConnected : J.OrdConnected
  mapsTo : MapsTo t N J
  isCompact_inter (K : Set ℝ) : IsCompact K → K ⊆ J → IsCompact (N ∩ t ⁻¹' K)

/-- A function of the time, extended by zero. -/
theorem MetricFrame.IsProduct.contMDiff_indicator [T2Space M] {t : M → ℝ} {N : Set M} {J : Set ℝ}
    (h : T.IsProduct t N J) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hJ : tsupport χ ⊆ J) : ContMDiff I 𝓘(ℝ) ∞ (N.indicator fun x => χ (t x)) ∧
    HasCompactSupport (N.indicator fun x => χ (t x)) ∧
    tsupport (N.indicator fun x => χ (t x)) ⊆ N ∩ t ⁻¹' tsupport χ := by
  have hK := h.isCompact_inter _ hc hJ
  have h0 : ∀ x ∉ N ∩ t ⁻¹' tsupport χ, N.indicator (fun x => χ (t x)) x = 0 := fun x hx => by
    by_cases hxN : x ∈ N
    · rw [indicator_of_mem hxN]
      exact image_eq_zero_of_notMem_tsupport fun h' => hx ⟨hxN, h'⟩
    · exact indicator_of_notMem hxN _
  refine ⟨MetricBundle.isSmooth_trivial.1 (MetricBundle.isSmooth_of_isClosed (T := T) hK.isClosed
    (fun x hx => MetricBundle.isSmoothAt_trivial.2 ?_) h0), .intro hK h0,
    closure_minimal (Function.support_subset_iff'.2 h0) hK.isClosed⟩
  refine ((hχ.contMDiff.contMDiffAt (x := t x)).comp x
    (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hx.1))).congr_of_eventuallyEq ?_
  filter_upwards [h.isOpen.mem_nhds hx.1] with y hy using indicator_of_mem hy _

end FurtherProofs.InstantonKnot
