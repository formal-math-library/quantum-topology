/-
Bundles over bifolds of dimension three without flat connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FlatSections
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TwistedFibre
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Bifold

/-!
# Bundles without flat connections

A flat connection over a bifold has holonomy of order two round the singular set.  So there is none
if near a singular point all regular points lie in one simply connected open set of regular points.

## Main result

* `FurtherProofs.Orbifold.Official.exists_curvature_ne_zero`: no connection is flat.
-/

open scoped Manifold Quaternion
open Set Topology InstantonWeb

noncomputable section

namespace FurtherProofs.Orbifold.Official

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  [LindelofSpace M] [T2Space M] {A : BifoldAtlas 3 I M S} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}
  (hB : P.IsConnection B) {b : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **No connection is flat** if near a singular point all regular points lie in one simply
connected open set of regular points. -/
theorem exists_curvature_ne_zero {Z : Type*} [TopologicalSpace Z] [SimplyConnectedSpace Z]
    [LocallyPathConnectedSpace Z] (hb : (quaternionBundle g ho hA hB).IsConnection b) {f : Z → M}
    (hf : IsOpenEmbedding f) (hfS : ∀ z, f z ∉ S) {p : M} (hp : p ∈ S)
    (h : ∀ᶠ q in 𝓝 p, q ∉ S → q ∈ range f) :
    ∃ i j q, (quaternionBundle g ho hA hB).curvature b i j q ≠ 0 := by
  by_contra! h0
  obtain ⟨v, hv⟩ := isTwistedAt_quaternionBundle g ho hA hB hp
  have hF (i j : Fin 3) (q : Bifold A) :
      ((quaternionBundle g ho hA hB).recentre hb.1).curvatureMap i j q = 0 := by
    have h3 := congrFun (congrFun (congrFun (QuaternionBundle.curvature_recentre hb 0) i) j) q
    rw [add_zero, h0] at h3
    exact ContinuousLinearMap.ext fun u => (InstantonKnot.QuaternionBundle.curvatureMap_apply
      ((quaternionBundle g ho hA hB).recentre hb.1).onCover i j (lift q) u).trans
        ((congrArg (⁅·, u⁆) h3).trans (by simp [Ring.lie_def]))
  obtain ⟨φ, hφ, hφv⟩ := MetricBundle.exists_isSmooth_apply_eq (X := Bifold A) hF
    (isSlight_compl_regular A) (f := fun w => ⟨f w, (lift_mem_regular_iff_notMem _).2 (hfS w)⟩)
    (.of_comp _ RegularPart.isOpenEmbedding_val hf) (h.mono fun q hq hqr =>
      (hq ((lift_mem_regular_iff_notMem _).1 hqr)).imp fun w hw => Subtype.ext hw) v
  exact hv φ (hφ.isSmoothAt p) hφv

end FurtherProofs.Orbifold.Official
