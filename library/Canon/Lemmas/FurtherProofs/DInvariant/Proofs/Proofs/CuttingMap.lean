import Canon.Bridge.Proofs.Heegaard.Diagram
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.NodeFunction
import Canon.Other.Proofs.Lemmas.Manifold.HeegaardSplittingManifold

/-!
# Cutting maps of handlebodies

Let curves on the boundary of a handlebody bound a system of discs and leave the boundary
connected. Thickened, the discs are slabs of a compact manifold, so the curves have a cutting map.

## Main results

* `FurtherProofs.DInvariant.nonempty_cuttingMap`.
-/

open Set

namespace FurtherProofs.DInvariant

/-- **Curves that bound a system of discs** of a handlebody and leave its boundary connected have a
cutting map. -/
theorem nonempty_cuttingMap {M : Type*} [TopologicalSpace M] [T2Space M] {g m : ℕ} {U F : Set M}
    {c : Fin m → Set M} (hU : Canon.IsHandlebody g U)
    (hF : Subtype.val '' Canon.manifoldBoundary 3 U = F)
    (hd : Canon.Floer.Heegaard.BoundsDiscSystem U F c) (hc : IsPreconnected (F \ ⋃ i, c i)) :
    Nonempty (Canon.CuttingMap U F c) := by
  obtain ⟨e, hslab, hdisj, hball⟩ := hd
  choose hemb hsub hrim hmid using hslab
  have hs : Canon.SlabsInBody e U F :=
    { isManifold := hU.isTopologicalManifoldWithBoundary
      isCompact := isCompact_iff_compactSpace.2 hU.compactSpace
      boundary_eq := hF
      isEmbedding := hemb
      range_subset := hsub
      mem_iff := hrim
      disjoint := hdisj }
  exact hs.nonempty_cuttingMap (nonempty_coe_sort.1 hU.connectedSpace.toNonempty) hball hc hmid

end FurtherProofs.DInvariant
