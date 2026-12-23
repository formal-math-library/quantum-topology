/-
Maps close to a homeomorphism and the handles over the triangles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ConnectedTriangles
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.HandleSystem

/-!
# Arf invariants over the triangles

A homeomorphism of closed four-manifolds that preserves the orientations is homotopic, by a small
homotopy, to a map which is standard over the edges of a given triangulation, and for which the part
over each triangle is a connected surface with one boundary circle, with handles about which the
Arf invariant is counted.

## Main result

* `HandleCalculus.Gompf.exists_hasArf_triangles`
-/

open HandleCalculus.Wall (ClosedFour)
open EulerVect (carrier)
open scoped Manifold ContDiff

namespace HandleCalculus.Gompf

/-- **Arf invariants over the triangles.**  A homeomorphism that preserves the orientations is
homotopic to a map with its graph in a given neighbourhood of that of the homeomorphism, which is
standard over the edges and has an Arf invariant over each triangle. -/
theorem exists_hasArf_triangles {M N : ClosedFour} {T : TriangulationB N.carrier}
    (hT : T.IsOfClass (𝓡∂ 4) ∞) {h : M.carrier ≃ₜ N.carrier}
    (hh : M.orientation.HomeomorphPreserves N.orientation h) {O : Set (M.carrier × N.carrier)}
    (hO : IsOpen O) (hhO : ∀ x, (x, h x) ∈ O) :
    ∃ G : C(M.carrier, N.carrier), (h : C(M.carrier, N.carrier)).Homotopic G ∧
      (∀ x, (x, G x) ∈ O) ∧ IsStandardOver G (skeleton T 2) ∧
      ∃ o : T.Simplex 2 → ZMod 2, ∀ s : T.Simplex 2, HasArf G (T.simplex s.1) (o s) := by
  obtain ⟨G, hG, hGO, hs, hr⟩ := exists_isConnected_triangles hT hh hO hhO
  refine ⟨G, hG, hGO, hs, Classical.axiomOfChoice fun s => ?_⟩
  exact exists_hasArf_of_isConnected hT (fun q hq => hs q
    (Nat.lt_succ_iff.1 ((Finset.card_lt_card hq).trans_eq s.2.2))) (hr s).1 (hr s).2

end HandleCalculus.Gompf
