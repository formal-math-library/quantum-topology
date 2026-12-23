/-
Isomorphisms of marked connections over a cylindrical end which lift to determinant one.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Marking
import Canon.Lemmas.FurtherProofs.Orbifold.Official.MovedParts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceLifts

/-!
# Lifts over a cylindrical end

Over a cylindrical end the marked bundles are products of the times with bundles over the slices.
An isomorphism of them lifts to determinant one over the end if one of its slices does.

## Main definition

* `FarTopology.Excision.CylindricalEnd.zeroSlice`: the slices of a section.

## Main result

* `FarTopology.Excision.CylindricalEnd.isCompatible_zeroSlice_iff`
-/

open scoped Manifold
open Set InstantonWeb FurtherProofs.Orbifold.Official
open GaugeAnalysis.BifoldConnection (isCompatible_mono)

noncomputable section

namespace FarTopology.Excision

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  {S₄ w₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S w : Set M} {A₃ : BifoldAtlas 3 (𝓡 3) M S}
  {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {collar : ℝ × M → W} {T : Set ℝ}

/-- The slice of a section at the time `t` of an end. -/
def CylindricalEnd.zeroSlice (e : CylindricalEnd g g₃ collar T) (τ : FrameZeroForm A) (t : ℝ) :
    FrameZeroForm A₃ :=
  fun i x => τ (e.index i) (timeCons t x)

/-- **Isomorphisms of marked bundles over an end** lift to `SU(2)` over an open set of the slices
if one of their slices does. -/
theorem CylindricalEnd.isCompatible_zeroSlice_iff (e : CylindricalEnd g g₃ collar T)
    {c c' : MarkedConnection A univ w₄} {α α' : MarkedConnection A₃ univ w} {T₁ T₂ : Set ℝ}
    (hc : e.IsAsymptotic c α T₁) (hc' : e.IsAsymptotic c' α' T₂) {τ : FrameZeroForm A}
    (hτ : c.bundle.IsBundleIso c'.bundle τ) {r r' : ℝ} (hr : Ioo r r' ⊆ T) {t : ℝ}
    (ht : t ∈ Ioo r r') {R : Set M} (hR : IsOpen R) (hRw : R ⊆ univ \ (S ∪ w)) :
    α.spin.IsCompatible α'.spin R (e.zeroSlice τ t) ↔
      c.spin.IsCompatible c'.spin (collar '' (Ioo r r' ×ˢ R)) τ := by
  refine (e.isPiece.isCompatible_slice_iff hc'.1 ⟨hc.2.1, hc.2.2.1⟩ ⟨hc'.2.1, hc'.2.2.1⟩ hτ (hr ht)
    (subset_inter hRw hRw)).trans ⟨fun h => ?_, isCompatible_mono (image_mono
      (prod_mono_left (singleton_subset_iff.2 ht)))⟩
  rcases R.eq_empty_or_nonempty with rfl | hne
  · simpa using h
  have : Nonempty M := ⟨hne.some⟩
  let φ : OpenPartialHomeomorph (ℝ × M) W := e.isPiece.map
  have h1 : Ioo r r' ×ˢ R ⊆ φ.source := fun q hq => ⟨hr hq.1, trivial⟩
  have h2 : collar '' (Ioo r r' ×ˢ R) ⊆ univ \ (S₄ ∪ w₄) := by
    rintro _ ⟨⟨s, m⟩, ⟨hs, hm⟩, rfl⟩
    obtain ⟨p, hp, x, hx, rfl⟩ := α.spin.exists_piece m (hRw hm)
    rw [← e.chart_index p.1 s (hr hs) x ((α.spin.isOpen_piece p hp).2 x hx).1.1]
    exact ((c.spin.isOpen_piece _ (hc.2.1 p hp)).2 (timeCons s x) ⟨hr hs, hx⟩).2
  refine isCompatible_image_of_homotopy φ hτ (isOpen_Ioo.prod hR) h1 (subset_inter h2 h2) h
    (f := fun q => ((1 - q.1) * q.2.1 + q.1 * t, q.2.2)) (by fun_prop) (fun q hq => ?_) (by simp)
    fun q hq => ⟨(t, q.2), ⟨rfl, hq.2⟩, congrArg collar (Prod.ext (by simp) rfl)⟩
  exact ⟨convex_Ioo r r' hq.2.1 ht (sub_nonneg.2 hq.1.2) hq.1.1 (by ring), hq.2.2⟩

end FarTopology.Excision
