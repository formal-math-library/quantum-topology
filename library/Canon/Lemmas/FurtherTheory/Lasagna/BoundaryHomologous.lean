/-
Two fundamental cycles of a compact manifold with boundary are homologous relative to the boundary.
-/
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.Lasagna.Decomposition.SurfaceComparison
import Canon.Lemmas.Manifold.CollarCollapse
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar

/-!
# Uniqueness of fundamental cycles relative to the boundary

Two fundamental cycles of a compact oriented manifold agree at every interior point, so they are
homologous relative to each neighbourhood of the boundary; a collapse of a collar then pushes the
difference into the boundary itself.

## Main results

* `AlgebraicTopology.HomologousRel.of_collapse`: a homotopy which keeps a subset and in the end
  carries a neighbourhood into it.
* `Manifold.IsFundamentalCycle.homologousRel_boundary`: uniqueness relative to the boundary.
-/

open scoped Manifold ContDiff
open Set AlgebraicTopology

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- If a homotopy from the identity keeps `B` in itself and carries `N` into `B` in the end, then
cycles modulo `B` that are homologous relative to `N` are homologous relative to `B`. -/
theorem HomologousRel.of_collapse {B N : Set X} (G : C(unitInterval × X, X))
    (h0 : ∀ x, G (0, x) = x) (hB : ∀ t, ∀ x ∈ B, G (t, x) ∈ B) (hN : ∀ x ∈ N, G (1, x) ∈ B)
    {n : ℕ} {z z' : singularChain X (n + 1)}
    (hz : singularChainBoundary X (n + 1) z ∈ singularChainsIn X B n)
    (hz' : singularChainBoundary X (n + 1) z' ∈ singularChainsIn X B n)
    (h : HomologousRel N z z') : HomologousRel B z z' := by
  have hid : homotopySlice G 0 = ContinuousMap.id X := ContinuousMap.ext h0
  have hpid : ∀ y : singularChain X (n + 1), singularChainPush (n + 1) (ContinuousMap.id X) y = y :=
    fun y => by
      rw [singularChainPush, Finsupp.lmapDomain_apply,
        show singularSimplexMap (n + 1) (ContinuousMap.id X) = id from
          funext fun s => SingularSimplex.ext_toMap fun _ => rfl, Finsupp.mapDomain_id]
  have key : ∀ {y : singularChain X (n + 1)},
      singularChainBoundary X (n + 1) y ∈ singularChainsIn X B n →
      HomologousRel B y (singularChainPush (n + 1) (homotopySlice G 1) y) := fun {y} hy =>
    ⟨prismOperator G (n + 1) y, prismOperator G n (singularChainBoundary X (n + 1) y),
      prismOperator_mem_singularChainsIn G n (fun x hx t => hB t x hx) hy, by
        rw [singularChainBoundary_prismOperator_succ, hid, hpid]⟩
  exact (key hz).trans ((h.push (homotopySlice G 1) hN).trans (key hz').symm)

end AlgebraicTopology

namespace Manifold

variable {m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

/-- **Two fundamental cycles of a compact oriented manifold are homologous relative to its
boundary.** -/
theorem IsFundamentalCycle.homologousRel_boundary {o : Orientation (𝓡∂ (m + 1)) M} {n : ℕ}
    {z z' : singularChain M (n + 1)} (hz : IsFundamentalCycle o z) (hz' : IsFundamentalCycle o z') :
    HomologousRel ((𝓡∂ (m + 1)).boundary M) z z' := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary M) :=
    BoundaryChart.boundaryChartedSpace (m + 1) M
  obtain ⟨c, -, hc, hc0, -⟩ := exists_collar_boundary_halfSpace (m := m) (M := M)
  have : CompactSpace ((𝓡∂ (m + 1)).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ (m + 1)) (M := M) (n := ∞) (by simp)).isCompact
  let N : Set M := c '' {p | halfLineCoord p.1 < 1}
  have hNo : IsOpen N :=
    hc.isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hbN : (𝓡∂ (m + 1)).boundary M ⊆ N := fun x hx => ⟨(halfLineMk 0, ⟨x, hx⟩), by
    show halfLineCoord (halfLineMk 0) < 1
    rw [halfLineCoord_mk_of_nonneg le_rfl]
    exact zero_lt_one, hc0 ⟨x, hx⟩⟩
  refine HomologousRel.of_collapse (N := N) (collarCollapse hc).toContinuousMap
    (collarCollapse hc).apply_zero (fun t x hx => ?_) ?_ hz.2.1 hz'.2.1 ?_
  · have h := collarCollapse_apply_zero hc t (⟨x, hx⟩ : (𝓡∂ (m + 1)).boundary M)
    rw [hc0] at h
    show collarCollapse hc (t, x) ∈ _
    rw [h]
    exact hx
  · rintro _ ⟨p, hp, rfl⟩
    show collarCollapse hc (1, c p) ∈ _
    rw [collarCollapse_one_apply_of_le hc (le_of_lt hp), hc0]
    exact p.2.2
  · have hi : ∀ x ∈ Nᶜ, (𝓡∂ (m + 1)).IsInteriorPoint x := fun x hx =>
      ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h => hx (hbN h)
    have hmem : ∀ u : singularChain M (n + 1),
        singularChainBoundary M (n + 1) u ∈ singularChainsIn M ((𝓡∂ (m + 1)).boundary M) n →
        singularChainBoundary M (n + 1) u ∈ singularChainsIn M Nᶜᶜ n := fun u hu => by
      rw [compl_compl]
      exact singularChainsIn_mono hbN _ hu
    have hloc : ∀ x ∈ Nᶜ, HomologousRel {x}ᶜ (z' - z) 0 := fun x hx => by
      obtain ⟨e, u, hu, he⟩ := IsLocalCycleAt.homologousRel hz.1 (hi x hx)
        (hz.2.2 x (hi x hx)) (hz'.2.2 x (hi x hx))
      exact ⟨-e, -u, Submodule.neg_mem _ hu, by rw [map_neg, he]; abel⟩
    have h := (isLocallyDetected_of_isInteriorPoint hz.1 hNo.isClosed_compl.isCompact hi).2 (z' - z)
      (by rw [map_sub]; exact Submodule.sub_mem _ (hmem z' hz'.2.1) (hmem z hz.2.1)) hloc
    rw [compl_compl] at h
    exact HomologousRel.of_sub h

end Manifold

end
