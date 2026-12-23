/-
Marked bifold bundles over closed three-manifolds are isomorphic.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Marking
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FlatMarking
import Canon.Lemmas.FurtherProofs.Orbifold.Official.LocalGroups
import Canon.Lemmas.FurtherProofs.Orbifold.Official.NearSingular
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SlightLocus
import Canon.Lemmas.FurtherProofs.Orbifold.Official.UnitRatios
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Slices

/-!
# Marked bundles over closed three-manifolds

The bundle of a marked connection over a closed three-manifold with a link and a curve is unique up
to isomorphisms of determinant one.

## Main results

* `FurtherProofs.Orbifold.Official.exists_isIsoOver_of_isLocallyDouble`: isomorphisms near each
  point.
* `FurtherProofs.Orbifold.Official.exists_isBundleIso_isCompatible`: closed three-manifolds.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

/-- **Marked bundles are isomorphic near each point** of a bifold with local groups of order at most
two. -/
theorem exists_isIsoOver_of_isLocallyDouble {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [LindelofSpace M] [T2Space M] [ChartedSpace H M] {S w : Set M}
    {A : BifoldAtlas n I M S} (hd : IsLocallyDouble 𝓘(ℝ, Coord n) (Bifold A)) (hS : IsClosed S)
    (hw : IsClosed w) (hf : ∀ m ∈ w \ S, IsFlatAt w m) (c c' : MarkedConnection A univ w) (m : M) :
    ∃ O τ, IsOpen O ∧ m ∈ O ∧ IsIsoOver c.bundle c'.bundle O τ ∧
      c.spin.IsCompatible c'.spin (O ∩ (univ \ (S ∪ w))) τ := by
  set y : Over A := lift (m : Bifold A)
  obtain ⟨s, hs⟩ := isDoubleAt_iff.1 (hd y)
  have hm : A.chart y.index y.coord = m := (chart_coord y).trans (proj_lift (X := Bifold A) m)
  obtain ⟨O, τ, hO, hmO, hτ, h⟩ := exists_isIsoOver_isCompatible c.isMarking c'.isMarking
    isOpen_univ hS hw (fun m hm => hf m ⟨hm.1.1, hm.2⟩) y.coord_mem (mem_univ _) hs
  exact ⟨O, τ, hO, hm ▸ hmO, hτ, GaugeAnalysis.BifoldConnection.isCompatible_mono
    (T := O \ (S ∪ w)) (fun _ h => ⟨h.1, h.2.2⟩) h⟩

/-- **Marked bundles over closed three-manifolds** are isomorphic. -/
theorem exists_isBundleIso_isCompatible {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {K w : Set M}
    {A : BifoldAtlas 3 (𝓡 3) M K} (g : BifoldMetric A) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) (hd : IsLocallyDouble 𝓘(ℝ, Coord 3) (Bifold A))
    (hK : IsClosed K) (hw : InstantonFloer.IsLinkLocus K w) (c c' : MarkedConnection A univ w) :
    ∃ σ, c.bundle.IsBundleIso c'.bundle σ ∧
      c.spin.IsCompatible c'.spin (univ \ (K ∪ w)) σ := by
  choose O τ hO hm hτ hc using exists_isIsoOver_of_isLocallyDouble hd hK hw.1
    (fun _ => isFlatAt_of_isLinkLocus hw) c c'
  obtain ⟨u, hu, hs, h⟩ := exists_units g ho hA c'.isConnection (L := c.spin) (L' := c'.spin)
    (compl_eq_univ_sdiff (K ∪ w) ▸ isSlight_of_isLinkLocus A hw) hO (fun m => ⟨m, hm m⟩) hτ hc
  obtain ⟨f, hf, h0⟩ := (quaternionBundle g ho hA c'.isConnection).exists_forall_ne_zero hd hO
    (fun x => ⟨x, hm x⟩) (g := u) (fun k x => norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)) hs
  exact h f h0 hf

end FurtherProofs.Orbifold.Official
