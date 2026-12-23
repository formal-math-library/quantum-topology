import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Lasagna.Decomposition.SurfaceCycle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Components.Cohomology

/-!
# Fundamental cycles of pieces

A compact oriented manifold over the half-space has a fundamental cycle, by a collar.  When it is
the union of finitely many disjoint open pieces, the images of fundamental cycles of the pieces add
up to a fundamental cycle.

## Main results

* `FurtherProofs.DInvariant.Manifold.exists_isFundamentalCycle_halfSpace`
* `FurtherProofs.DInvariant.Manifold.IsFundamentalCycle.sum_push_pieces`
-/

open scoped Manifold ContDiff

open Set TopologicalSpace AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

variable {m : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

/-- A compact oriented smooth manifold over the half-space has a fundamental cycle. -/
theorem exists_isFundamentalCycle_halfSpace [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation (𝓡∂ (m + 1)) M) :
    ∃ z : singularChain M (m + 1), IsFundamentalCycle o z := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary M) :=
    BoundaryChart.boundaryChartedSpace (m + 1) M
  have : CompactSpace ((𝓡∂ (m + 1)).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ (m + 1)) (M := M) (n := ∞) (by simp)).isCompact
  obtain ⟨c, hc, hopen, hc0, hci⟩ := exists_collar_boundary_halfSpace (m := m) (M := M)
  refine exists_isFundamentalCycle_of_boundary_collar o finrank_euclideanSpace_fin hc
    hopen.injective (Subset.antisymm (fun x hx => ⟨(halfLineMk 0, ⟨x, hx⟩), ?_, hc0 ⟨x, hx⟩⟩) ?_)
  · show halfLineCoord (halfLineMk 0) = 0
    exact halfLineCoord_mk_of_nonneg le_rfl
  · rintro _ ⟨⟨t, x⟩, ht, rfl⟩
    have h0 : t = halfLineMk 0 :=
      halfLine_ext ((show halfLineCoord t = 0 from ht).trans
        (halfLineCoord_mk_of_nonneg le_rfl).symm)
    rw [h0, hc0]
    exact x.2

variable {ι : Type*} [Fintype ι] {U : ι → Opens M}

/-- The sum of the images of fundamental cycles of finitely many disjoint open pieces that cover a
manifold is a fundamental cycle of the manifold. -/
theorem IsFundamentalCycle.sum_push_pieces {o : Manifold.Orientation (𝓡∂ (m + 1)) M}
    (hd : Pairwise fun i j => Disjoint (U i : Set M) (U j)) (hc : ∀ x, ∃ i, x ∈ U i) {n : ℕ}
    {z : ∀ i, singularChain (U i) n} (hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = n)
    (hz : ∀ i, IsFundamentalCycle (o.restrictOpens (U i)) (z i)) :
    IsFundamentalCycle o (∑ i, singularChainPush n (opensInclusion (U i)) (z i)) := by
  classical
  refine isFundamentalCycle_iff.2 ⟨hn, ?_, fun x hx => ?_⟩
  · rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ _
      (fun y hy => ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 hy)
      (isFundamentalCycle_iff.1 (hz i)).2.1
  · obtain ⟨i, hi⟩ := hc x
    have hxi : (𝓡∂ (m + 1)).IsInteriorPoint (⟨x, hi⟩ : U i) :=
      ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 hx
    have hpush := IsLocalCycleAt.push (o := o.restrictOpens (U i)) (o' := o) hn
      (opensInclusion (U i)) (x := (⟨x, hi⟩ : U i)) hxi hx
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (o.restrictOpens_preserves (U i) ⟨x, hi⟩) (fun y h => Subtype.ext h)
      ((isFundamentalCycle_iff.1 (hz i)).2.2 _ hxi)
    refine hpush.of_homologousRel ⟨0, ∑ j ∈ Finset.univ.erase i,
      singularChainPush n (opensInclusion (U j)) (z j),
      Submodule.sum_mem _ fun j hj => singularChainPush_mem_singularChainsIn_of_forall _
        (opensInclusion (U j)) (T := {x}ᶜ) (fun (y : U j) (hy : (y : M) = x) => disjoint_left.1
          (hd (Finset.ne_of_mem_erase hj)) y.2 (hy ▸ hi)) (z j), ?_⟩
    rw [map_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    abel

end FurtherProofs.DInvariant.Manifold

end
