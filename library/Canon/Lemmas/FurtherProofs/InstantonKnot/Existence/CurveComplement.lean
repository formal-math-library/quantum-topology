/-
The complement of a transverse curve is connected.
-/
import Canon.InstantonFloer.Admissible.Sutured
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.OffCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.DeterminantOne

/-!
# The complement of a transverse curve

A transverse curve in a connected three-manifold is near each of its points a straight line, and so
its complement is connected.

## Main results

* `FurtherProofs.InstantonKnot.isClosed_and_isLocallyStraight`: the curve is locally straight.
* `FurtherProofs.InstantonKnot.preconnectedSpace_offCurve`: the complement is connected.
-/

open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace GaugeAnalysis GaugeAnalysis.Marking
open InstantonFloer.Admissible (IsTransverseCurve)

namespace FurtherProofs.InstantonKnot

section Topology

variable {M : Type*} [TopologicalSpace M] {w : Set M}

/-- A closed set that is a straight line near each of its points does not separate a connected
space. -/
theorem isPreconnected_compl_of_isLocallyStraight [PreconnectedSpace M] (hw : IsLocallyStraight w) :
    IsPreconnected wᶜ := by
  intro u v hu hv huv hwu hwv
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hcov : (univ : Set M) ⊆ closure (wᶜ ∩ u) ∪ closure (wᶜ ∩ v) := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_left.2 huv]
    exact (Official.dense_compl hw).closure_eq.ge
  obtain ⟨m, -, hmu, hmv⟩ := isPreconnected_closed_iff.1 isPreconnected_univ _ _ isClosed_closure
    isClosed_closure hcov (by simpa using hwu.mono subset_closure)
      (by simpa using hwv.mono subset_closure)
  have hno : ∀ z, z ∈ wᶜ → z ∈ u → z ∈ v → False := fun z h1 h2 h3 =>
    (hne.subset ⟨h1, h2, h3⟩ : z ∈ (∅ : Set M))
  by_cases hm : m ∈ w
  · obtain ⟨N, hN, -, hpre, -⟩ := Official.exists_isPreconnected_sdiff hw hm univ_mem
    obtain ⟨a, haN, haw, hau⟩ := mem_closure_iff_nhds.1 hmu N hN
    obtain ⟨b, hbN, hbw, hbv⟩ := mem_closure_iff_nhds.1 hmv N hN
    obtain ⟨z, hz, hzu, hzv⟩ := hpre u v hu hv (fun z hz => huv hz.2) ⟨a, ⟨haN, haw⟩, hau⟩
      ⟨b, ⟨hbN, hbw⟩, hbv⟩
    exact hno z hz.2 hzu hzv
  · rcases huv hm with h | h
    · obtain ⟨z, hz, hzw, hzv⟩ := mem_closure_iff_nhds.1 hmv u (hu.mem_nhds h)
      exact hno z hzw hz hzv
    · obtain ⟨z, hz, hzw, hzu⟩ := mem_closure_iff_nhds.1 hmu v (hv.mem_nhds h)
      exact hno z hzw hzu hz

end Topology

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {θ : M → ℂ} {w : Set M}

/-- A transverse curve is closed and near each of its points a straight line. -/
theorem isClosed_and_isLocallyStraight (hw : IsTransverseCurve (𝓡 3) θ w) :
    IsClosed w ∧ IsLocallyStraight w := by
  obtain ⟨k, c, hemb, hdisj, rfl, hv⟩ := hw
  exact isLocallyStraight_of_circles finrank_euclideanSpace_fin (fun a => c a)
    (fun a => (c a).contMDiff) hemb hdisj fun a t => (hv a t).1

/-- The complement of a transverse curve is connected. -/
theorem preconnectedSpace_offCurve [ConnectedSpace M] (hwc : IsClosed w)
    (hw : IsTransverseCurve (𝓡 3) θ w) : PreconnectedSpace (offCurve hwc) :=
  isPreconnected_iff_preconnectedSpace.1 (by
    have h : ((offCurve hwc : Opens M) : Set M) = wᶜ := Set.ext fun x => mem_offCurve hwc
    rw [h]
    exact isPreconnected_compl_of_isLocallyStraight (isClosed_and_isLocallyStraight hw).2)

end FurtherProofs.InstantonKnot
