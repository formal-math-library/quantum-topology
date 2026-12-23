/-
Isomorphisms of bundles over a cobordism which respect the marking on one slice.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.Joined
import Canon.Lemmas.FurtherProofs.Orbifold.Official.MovedLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceSlices

/-!
# Markings on one slice

The marked region of a cobordism can often be moved to a slice of an end.  Then marked bundles are
the same if they are isomorphic and the isomorphism respects the markings there.

## Main results

* `InstantonWeb.CylinderCobordism.isCompatible_of_slice`
* `InstantonWeb.CylinderCobordism.sameBundle_of_isCompatible_slice`
-/

open Set GaugeAnalysis.BifoldConnection
open GaugeAnalysis.MarkedExamples (isOpen_range)
open FurtherProofs.FoamMaps (IsMarkedPullBack)
open FurtherProofs.Orbifold.Official (isCompatible_of_homotopy)

namespace InstantonWeb.CylinderCobordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}
  {g : BifoldMetric A} {π : Perturbation A U w} {g' : BifoldMetric A'}
  {π' : Perturbation A' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  {X : CylinderCobordism g π g' π' S₄ U₄ w₄} {α α' : MarkedConnection A U w}
  {c c' : MarkedConnection X.atlas U₄ w₄} {τ : FrameZeroForm X.atlas}

variable (hc : IsMarkedPullBack c α (Iio 0) X.left.index)
  (hc' : IsMarkedPullBack c' α' (Iio 0) X.left.index) (hτ : c.bundle.IsBundleIso c'.bundle τ)
  {t : ℝ} (ht : t < 0) (h : α.spin.IsCompatible α'.spin (U \ (S ∪ w))
    fun i x => τ (X.left.index i) (timeCons t x)) {f : ℝ × (ℝ × M) → ℝ × M}
  (hf : ContinuousOn f (Icc 0 1 ×ˢ (U₄ \ (S₄ ∪ w₄))))
  (hfm : MapsTo f (Icc 0 1 ×ˢ (U₄ \ (S₄ ∪ w₄))) (U₄ \ (S₄ ∪ w₄)))
  (hf' : ∀ p ∈ U₄ \ (S₄ ∪ w₄), f (0, p) = p ∧ (f (1, p)).1 = t)
include hc hc' hτ ht h hf hfm hf'

/-- **Isomorphisms which respect the marking on one slice** respect it everywhere if the marked
region can be moved there. -/
theorem isCompatible_of_slice : c.spin.IsCompatible c'.spin (U₄ \ (S₄ ∪ w₄)) τ := by
  have hX := X.left.isPiece isOpen_Iio
  refine isCompatible_of_homotopy hτ (isOpen_range c.spin)
    (subset_inter subset_rfl subset_rfl) ((hX.isCompatible_slice_iff hc'.1 hc.2 hc'.2 hτ ht
      (subset_inter subset_rfl subset_rfl)).1 h) hf hfm (fun p hp => (hf' p hp).1) fun p hp => ?_
  have h4 := hfm (x := (1, p)) ⟨⟨zero_le_one, le_rfl⟩, hp⟩
  have h5 := (hf' p hp).2
  generalize f (1, p) = m at h4 h5 ⊢
  obtain ⟨s, m⟩ := m
  obtain rfl : s = t := h5
  refine ⟨(s, m), ⟨rfl, ?_⟩, rfl⟩
  rw [← (X.marking_left s ht).1, ← (X.marking_left s ht).2]
  refine ⟨h4.1, fun h6 => h4.2 (h6.imp_left fun h6 => ?_)⟩
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart m
  rw [← X.left.chart_index i s ht x hx]
  exact (X.atlas.chart_mem_iff _ _ (hX.timeCons_mem ht hx)).2 fun h7 =>
    (A.chart_mem_iff i x hx).1 h6 (hX.isFree_iff.1 h7)

/-- Marked bundles are the same if an isomorphism respects the marking on one slice to which the
marked region can be moved. -/
theorem sameBundle_of_isCompatible_slice : c.SameBundle c' :=
  ⟨τ, hτ, isCompatible_of_slice hc hc' hτ ht h hf hfm hf'⟩

end InstantonWeb.CylinderCobordism
