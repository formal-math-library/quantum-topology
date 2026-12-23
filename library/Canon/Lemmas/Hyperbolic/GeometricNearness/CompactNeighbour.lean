/-
The neighbours of a closed hyperbolic manifold below its systole have its topological type.
-/
import Canon.Lemmas.Hyperbolic.GeometricNearness.Loops
import Canon.Lemmas.Hyperbolic.ManifoldStructure

/-!
# Neighbours of closed manifolds

When the whole of a compact hyperbolic manifold is thick, a connected manifold that is near it is
homeomorphic to it: the diffeomorphism of the thick parts is defined on a compact open set.
So the classes of the manifolds of one compact topological type form an open set, and a manifold
all of which is thick is not near one that has thin points.

## Main results

* `Hyperbolic.ManifoldStructure.IsNear.nonempty_homeomorph`: the homeomorphism.
* `Hyperbolic.ManifoldStructure.IsNear.thickPart_eq_univ`: thin points are seen by nearness.
* `Hyperbolic.CompleteFiniteVolumeManifold.isOpen_setOf_homeomorph`: the open set.
-/

open Set Topology

namespace Hyperbolic.ManifoldStructure

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- A connected manifold that is `(ε, K)`-near a compact one all of whose points are `ε`-thick is
homeomorphic to it. -/
theorem IsNear.nonempty_homeomorph [ConnectedSpace M] [Nonempty N] [CompactSpace N]
    {S : ManifoldStructure (n + 1) M} {T : ManifoldStructure (n + 1) N} {ε K : ℝ}
    (H : IsNear ε K S T) (hT : T.thickPart ε = univ) : Nonempty (M ≃ₜ N) := by
  obtain ⟨e, hsrc, himg, -, -, -⟩ := H
  have := S.t2Space
  rw [hT] at himg
  have ht : e.target = univ := univ_subset_iff.1 fun y hy => by
    obtain ⟨x, hx, rfl⟩ := himg.symm.subset hy
    exact e.map_source (hsrc hx)
  have hcpt : IsCompact e.source := by
    rw [← e.symm_image_target_eq_source, ht]
    exact isCompact_univ.image_of_continuousOn (ht ▸ e.continuousOn_symm)
  have hne : e.source.Nonempty := by
    obtain ⟨y⟩ := ‹Nonempty N›
    exact ⟨e.symm y, e.map_target (ht.symm ▸ mem_univ y)⟩
  have hs : e.source = univ := IsClopen.eq_univ ⟨hcpt.isClosed, e.open_source⟩ hne
  exact ⟨e.toHomeomorphOfSourceEqUnivTargetEqUniv hs ht⟩

/-- When a compact manifold all of whose points are `ε`-thick is `(ε, K)`-near a connected one, all
points of that manifold are `ε`-thick as well. -/
theorem IsNear.thickPart_eq_univ [CompactSpace M] [Nonempty M] [ConnectedSpace N]
    {S : ManifoldStructure (n + 1) M} {T : ManifoldStructure (n + 1) N} {ε K : ℝ}
    (H : IsNear ε K S T) (hS : S.thickPart ε = univ) : T.thickPart ε = univ := by
  obtain ⟨e, hsrc, himg, -, -, -⟩ := H
  have := T.t2Space
  rw [hS] at hsrc himg
  have hs : e.source = univ := univ_subset_iff.1 hsrc
  have himg' : e '' univ = e.target := by rw [← hs, e.image_source_eq_target]
  have hcpt : IsCompact e.target :=
    himg' ▸ isCompact_univ.image_of_continuousOn (hs ▸ e.continuousOn)
  rw [← himg, himg']
  exact IsClopen.eq_univ ⟨hcpt.isClosed, e.open_target⟩ (himg' ▸ univ_nonempty.image e)

end Hyperbolic.ManifoldStructure

namespace Hyperbolic.CompleteFiniteVolumeManifold

open FiniteVolumeHyperbolicManifold

/-- The classes of the manifolds of the topological type of a compact space form an open set. -/
theorem isOpen_setOf_homeomorph (n : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] :
    IsOpen {x : ClassUpToIsometry n | ∃ N, ClassUpToIsometry.mk N = x ∧
      Nonempty (N.Carrier ≃ₜ X)} := by
  rintro M ⟨N, hMN, ⟨g⟩⟩
  obtain ⟨f, -⟩ := ClassUpToIsometry.mk_eq_mk.1 hMN
  have : CompactSpace M.Carrier := (f.symm.trans g).symm.compactSpace
  have : ConnectedSpace M.Carrier := M.2.1
  obtain ⟨c, hc, hthick⟩ := M.hyperbolicStructure.exists_thickPart_eq_univ
  refine ⟨c, 2, hc, one_lt_two, ?_⟩
  rintro _ ⟨P, rfl, ε, -, hle, -, H⟩
  have : ConnectedSpace P.Carrier := P.2.1
  obtain ⟨e⟩ := H.nonempty_homeomorph (univ_subset_iff.1
    (hthick.symm.subset.trans (M.hyperbolicStructure.thickPart_anti hle)))
  exact ⟨P, rfl, ⟨e.trans (f.symm.trans g)⟩⟩

end Hyperbolic.CompleteFiniteVolumeManifold
