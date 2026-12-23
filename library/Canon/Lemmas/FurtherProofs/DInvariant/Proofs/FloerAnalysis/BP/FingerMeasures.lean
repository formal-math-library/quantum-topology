import Canon.Lemmas.FloerAnalysis.BP.CrossingMeasure
import Canon.Lemmas.Jordan.Arc
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound

/-!
# Measures of the pieces of a finger disc

At a common point of the new circles each piece has one of the four quarters.  At the other
crossings the half moon and the lens have measure zero and the tip zero or one half, the latter
where the new upper circle crosses old lower ones.  So a piece that is a region has Euler measure
one half.
-/

open Set Metric Filter Topology Manifold3 HeegaardFloer

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP

/-- An injective continuous map of a compact set is a homeomorphism of each part onto its
image. -/
theorem nonempty_homeomorph_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Nonempty X] {K s : Set X} (hK : IsCompact K) {e : X → Y}
    (he : ContinuousOn e K) (hi : InjOn e K) (hs : s ⊆ K) : Nonempty (↥(e '' s) ≃ₜ ↥s) := by
  have hg := Jordan.continuousOn_invFunOn hK he hi
  exact ⟨{
    toFun := fun y => ⟨Function.invFunOn e K y, by
      obtain ⟨_, x, hx, rfl⟩ := y
      rw [hi.leftInvOn_invFunOn (hs hx)]
      exact hx⟩
    invFun := fun x => ⟨e x, mem_image_of_mem e x.2⟩
    left_inv := fun ⟨y, x, hx, hy⟩ => Subtype.ext (by
      subst hy
      simp only [hi.leftInvOn_invFunOn (hs hx)])
    right_inv := fun ⟨x, hx⟩ => Subtype.ext (hi.leftInvOn_invFunOn (hs hx))
    continuous_toFun := continuous_induced_rng.2
      ((hg.mono (image_mono hs)).comp_continuous continuous_subtype_val fun y => y.2)
    continuous_invFun := continuous_induced_rng.2
      ((he.mono hs).comp_continuous continuous_subtype_val fun x => x.2) }⟩

variable (D : PointedDiagram)

/-- A function that vanishes near a crossing has point measure zero there. -/
theorem pointMeasureAt_eq_zero {f : D.Surface → ℤ}
    (hf : ∀ x ∉ circleSet D.lower ∪ circleSet D.upper, ∀ᶠ y in 𝓝 x, f y = f x) {p : D.Surface}
    (hp : p ∈ circleSet D.lower ∩ circleSet D.upper) (h0 : ∀ᶠ y in 𝓝 p, f y = 0) :
    pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) f p = 0 := by
  obtain ⟨e, ht, hps, he0, hsub, hax⟩ := exists_crossing_chart D hp h0
  rw [pointMeasureAt_eq_of_chart (a := range ∘ D.lower) (b := range ∘ D.upper) (eq_on_regions hf)
    (CornerChart.isCrossingChart_onUniv ht hps he0 hax)]
  have hval : ∀ i, f (quadrantPoint (CornerChart.onUniv e) i) = 0 := fun i =>
    hsub (e.map_target (ht ▸ sector_subset_ball i (CornerChart.middle_mem_sector i)))
  simp only [hval, Int.cast_zero, Finset.sum_const_zero, zero_div]

end FurtherProofs.DInvariant.FloerAnalysis.BP
