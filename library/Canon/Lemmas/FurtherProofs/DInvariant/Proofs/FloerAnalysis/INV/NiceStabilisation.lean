import Canon.Lemmas.Manifold3.CrossingChart
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Tactic.Have

/-!
# Nice stabilisations

A polygon whose closure lies in an open subspace is a polygon with as many corners there.  So a
stabilisation at a point of a region with a basepoint keeps a diagram nice: the other regions
only move.
-/

open Set Function Metric Topology Filter Manifold3 HeegaardFloer

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.INV

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {A B R : Set X}

/-- A crossing with a quarter in a set lies in its closure. -/
theorem mem_closure_of_cornerSet_subset {p : X} {c : OpenPartialHomeomorph (univ : Set X) ℂ}
    (hc : IsCrossingChart univ A B p c) {j : ZMod 4} (hd : cornerSet c j ⊆ R) : p ∈ closure R := by
  refine mem_closure_iff_nhds.2 fun N hN => ?_
  have h0 : (0 : ℂ) ∈ c.target := hc.1 ▸ mem_ball_self one_pos
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1
    ((continuous_subtype_val.continuousAt.comp (c.continuousAt_symm h0)).preimage_mem_nhds
      (show N ∈ 𝓝 ((c.symm 0 : (univ : Set X)) : X) by rwa [hc.2.1]))
  obtain ⟨z, hz, hzr⟩ := exists_mem_sector_inter_ball j hr
  exact ⟨_, hrN hzr, hd ⟨z, hz, rfl⟩⟩

end FurtherProofs.DInvariant.FloerAnalysis.INV

end
