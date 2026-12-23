import Canon.Bridge.Proofs.Heegaard.Stable.FlatSide
import Canon.Lemmas.Links2.RegularDomain.FirstCoordinate
import Canon.Published2.RegularDomain.Basic

/-!
# Locally flat open sets and regular domains

The proofs about Heegaard splittings use subsets of a 3-manifold that are the negative side of the
first coordinate of a smooth chart about each point of their frontier. These are the complements of
the official regular domains.

## Main results

* `Published2.Links.RegularDomain.isLocallyFlat_iff`
-/

open scoped ContDiff Manifold

namespace Published2.Links.RegularDomain

/-- **A subset of a 3-manifold is locally flat in the proofs exactly when its complement is an
official regular domain.** -/
theorem isLocallyFlat_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {U : Set M} :
    Bridge.Stable.IsLocallyFlat U ↔ IsRegularDomain 3 Uᶜ := by
  constructor
  · refine fun h => ⟨?_, fun x hx => ?_⟩
    · refine isClosed_compl_iff.2 (isOpen_iff_mem_nhds.2 fun x hx => by_contra fun hn => ?_)
      obtain ⟨e, -, hxe, hex, he⟩ :=
        h x ⟨subset_closure hx, fun hi => hn (mem_interior_iff_mem_nhds.1 hi)⟩
      simpa [hex] using (he x hxe).1 hx
    · by_cases hi : x ∈ interior Uᶜ
      · obtain ⟨e, he, hxe, heU, hpos⟩ :=
          Manifold.exists_mem_maximalAtlas_apply_zero_pos (n := 3) isOpen_interior hi
        exact ⟨e, hxe, he, Set.notMem_empty _, fun y hy => by
          simpa [(hpos y hy).le] using interior_subset (heU hy)⟩
      · obtain ⟨e, he, hxe, -, heU⟩ := h x (frontier_compl U ▸ ⟨subset_closure hx, hi⟩)
        exact ⟨e, hxe, he, Set.notMem_empty _, fun y hy => by simp [heU y hy]⟩
  · intro h x hx
    obtain ⟨e, hxe, he⟩ := h.2 x (h.1.frontier_subset (frontier_compl U ▸ hx))
    have hU : ∀ y ∈ e.source, y ∈ U ↔ e y 0 < 0 := fun y hy => by
      rw [← not_le, ← not_iff_not, not_not]
      simpa using he.mem_iff y hy
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
    obtain ⟨e', he', hxe', hex', hsub, hL⟩ := Bridge.Stable.exists_chart_coord he.mem_maximalAtlas
      isOpen_univ L.contDiff.contDiffOn hxe (Set.mem_univ _)
      (Bridge.Stable.apply_eq_zero_of_mem_frontier L.continuous hU hxe hx) fun h0 => by
        have := DFunLike.congr_fun (L.fderiv.symm.trans h0) (EuclideanSpace.single 0 1)
        simp [L] at this
    exact ⟨e', he', hxe', hex', fun y hy => (hU y (hsub hy)).trans (by rw [hL y hy]; rfl)⟩

end Published2.Links.RegularDomain
