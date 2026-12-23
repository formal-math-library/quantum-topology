/-
Surfaces off the tori of an excision which meet the link or the curve in an odd number of points.
-/
import Canon.TopologicalTheories.Excision.Setting
import Canon.Lemmas.InstantonFloer.CollarSurface
import Canon.Lemmas.InstantonFloer.TorusSlice
import Canon.Lemmas.InstantonFloer.TransverseSurface

/-!
# Odd surfaces off the tori of an excision

Each component of the manifold of an excision contains a closed oriented surface off the two tori
which meets the link, or the curve of the marking, in an odd number of points: a parallel copy of a
torus, or the surface of the non-integral condition.

## Main results

* `FarTopology.Excision.TorusExcision.exists_parallel_torus`
* `FarTopology.Excision.TorusExcision.IsNonIntegralAway.exists_surface`
-/

open Set Topology InstantonFloer

namespace FarTopology.Excision

/-- **Parallel copies of a torus** at some of the heights. -/
theorem TorusExcision.exists_parallel_torus {X X' : TwistedLink} (D : TorusExcision X X')
    (i : Fin 2) {κ : ℝ → ℝ} (hκ : IsOpenEmbedding κ) :
    ∃ S ⊆ range fun p : TorusLine => D.collar i (p.1, κ p.2), Disjoint S X.link ∧
      ∃ G, IsTransverseSurface X.curve S G ∧ Odd G.card := by
  obtain ⟨hc, -, -, hL, hC⟩ := D.isCollarPair.1 i
  let c : (Fin 2 → AddCircle (1 : ℝ)) × ℝ → X.Y := D.collar i ∘ Prod.map torusHomeo κ
  obtain ⟨S, hS⟩ := exists_isTransverseSurface_of_collar (c := c)
    (hc.comp (torusHomeo.isOpenEmbedding.prodMap hκ))
    TorusSlice.exists_isOpenEmbedding_plane nonempty_rOrientation_torus
  have hS0 (A : Set X.Y) (hA : c ⁻¹' A = ∅) : Disjoint S A := by
    obtain ⟨G, hG, h0⟩ := hS A ∅ (by simpa using hA)
    refine disjoint_left.2 fun x hx hxA => Finset.notMem_empty (⟨x, hx⟩ : S) ?_
    rw [← Finset.card_eq_zero.1 h0]
    exact (hG.mem_iff ⟨x, hx⟩).2 hxA
  obtain ⟨G, hG, hcard⟩ := hS X.curve (D.feet.map torusHomeo.symm.toEquiv.toEmbedding) (by
    rw [preimage_comp, hC]
    exact ext fun p => and_congr_left fun _ =>
      (Finset.mem_map_equiv (f := torusHomeo.symm.toEquiv)).symm)
  have hSc : S ⊆ range c := disjoint_compl_right_iff_subset.1 (hS0 _ (by simp))
  refine ⟨S, hSc.trans (range_subset_iff.2 fun p => ⟨(torusHomeo p.1, p.2), rfl⟩), hS0 _ ?_, G, hG,
    ?_⟩
  · exact preimage_eq_empty (hL.mono_left (range_comp_subset_range _ _)).symm
  · rw [hcard, Finset.card_map]
    exact D.odd_feet

/-- **Odd surfaces** in a connected open part of each component which misses the tori. -/
theorem TorusExcision.IsNonIntegralAway.exists_surface {X X' : TwistedLink}
    {D : TorusExcision X X'} (h : D.IsNonIntegralAway) (y : X.Y) :
    ∃ U ⊆ connectedComponent y \ D.tori, IsOpen U ∧ IsConnected U ∧ ∃ S ⊆ U,
      (∃ F, IsTransverseSurface X.link S F ∧ Odd F.card) ∨
        Disjoint S X.link ∧ ∃ G, IsTransverseSurface X.curve S G ∧ Odd G.card := by
  by_cases hy : Disjoint (connectedComponent y) D.tori
  · have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.Y
    exact ⟨connectedComponent y, subset_sdiff.2 ⟨Subset.rfl, hy⟩, isOpen_connectedComponent,
      isConnected_connectedComponent, h y hy⟩
  · obtain ⟨_, hy, hz⟩ := not_disjoint_iff.1 hy
    obtain ⟨i, q, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨S, hS, h1⟩ := D.exists_parallel_torus i Real.isOpenEmbedding_exp
    have hc := (D.isCollarPair.1 i).1
    have hc' : IsOpenEmbedding fun p : TorusLine => D.collar i (p.1, Real.exp p.2) :=
      hc.comp (IsOpenEmbedding.id.prodMap Real.isOpenEmbedding_exp)
    refine ⟨_, ?_, hc'.isOpen_range, isConnected_range hc'.continuous, S, hS, .inr h1⟩
    rintro _ ⟨p, rfl⟩
    refine ⟨connectedComponent_eq hy ▸ ?_,
      D.isCollarPair.notMem_coreTori i _ (Real.exp_ne_zero _)⟩
    exact (isPreconnected_range hc.continuous).subset_connectedComponent ⟨_, rfl⟩ ⟨_, rfl⟩

end FarTopology.Excision
