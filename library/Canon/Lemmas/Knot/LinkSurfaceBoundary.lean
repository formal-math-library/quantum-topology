/-
The number of boundary circles of a surface spanned by a link.
-/
import Canon.Knot.Seifert
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Knot.SeifertBoundary
import Canon.Lemmas.Knot.SeifertDiscParam
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Topology.FinitePieces

/-!
# The boundary circles of a surface spanned by a link

Let `F` be a subset of a 3-manifold which is a smooth surface without boundary near its points off
a link `L` and a smooth surface with boundary curve `L` near the points of `L`.  Then the points
of `F` that have no neighbourhood in `F` homeomorphic to an open subset of the plane are the
points of `L`.  So if `F` is a surface of finite type, it has as many boundary circles as `L` has
components, and the link is determined by `F`.

* `Knot.Link.subset_of_isSurfaceWithEdgeAt`: the link lies in the surface.
* `Knot.Link.component_inter_nonempty`: every component of a connected set containing the link
  meets it.
* `Knot.Link.carrier_eq_setOf_not_isSurfaceAt`: the link is the set of points of `F` near which
  `F` is not a surface without boundary.
* `Knot.Link.boundaryCount_eq_of_isSurface`: a surface of type `(g, b, 0)` spanned by a link
  with `n` components has `b = n`.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot.Link

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- A link lies in every set which is, near each point of the link, a surface with boundary curve
the link. -/
theorem subset_of_isSurfaceWithEdgeAt {L : Link (𝓡 3) M n} {F : Set M}
    (h2 : ∀ p ∈ L.carrier, IsSurfaceWithEdgeAt F L.carrier p) : L.carrier ⊆ F :=
  fun p hp => (h2 p hp).mem hp

/-- If a non-empty link lies in a connected set, every connected component of that set meets the
link. -/
theorem component_inter_nonempty {L : Link (𝓡 3) M n} {F : Set M} (hF : IsPreconnected F)
    (hsub : L.carrier ⊆ F) (hL : L.carrier.Nonempty) :
    ∀ p ∈ F, (connectedComponentIn F p ∩ L.carrier).Nonempty := fun p hp => by
  rw [hF.connectedComponentIn hp, inter_eq_right.2 hsub]
  exact hL

/-- The link is the set of points of a surface spanned by it near which the surface is not a
surface without boundary. -/
theorem carrier_eq_setOf_not_isSurfaceAt {L : Link (𝓡 3) M n} {F : Set M}
    (h1 : ∀ p ∈ F \ L.carrier, IsSurfaceAt F p)
    (h2 : ∀ p ∈ L.carrier, IsSurfaceWithEdgeAt F L.carrier p) :
    L.carrier = {p | p ∈ F ∧ ¬ IsSurfaceAt F p} := by
  ext p
  constructor
  · intro hp
    exact ⟨subset_of_isSurfaceWithEdgeAt h2 hp, fun h => h.not_isSurfaceWithEdgeAt hp (h2 p hp)⟩
  · rintro ⟨hpF, hp⟩
    by_contra hpL
    exact hp (h1 p ⟨hpF, hpL⟩)

/-- **The number of boundary circles of a surface spanned by a link** is the number of components
of the link: the points at which the surface is not planar are the points of the link. -/
theorem boundaryCount_eq_of_isSurface {L : Link (𝓡 3) M n} {F : Set M}
    (h1 : ∀ p ∈ F \ L.carrier, IsSurfaceAt F p)
    (h2 : ∀ p ∈ L.carrier, IsSurfaceWithEdgeAt F L.carrier p) {g b : ℕ}
    (hF : Surface.IsOfType F g b 0) : b = n := by
  have hT2 : T2Space F := hF.t2Space
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := hF
  have hM : ∀ x : Surface.standard g, Surface.IsPlanarAt x := fun x =>
    Surface.StandardModel.exists_chart g x
  rw [← Surface.card_connectedComponents_not_isPlanarAt_of_homeomorph (M := Surface.standard g)
    D (P : Set (Surface.standard g)) hM (fun j => (hD j).continuous)
    (fun j => (hD j).injective) hdisj P.finite_toSet hDP e]
  have hsub : L.carrier ⊆ F := subset_of_isSurfaceWithEdgeAt h2
  let f : Fin n → ℝ → F := fun i t => ⟨L i t, hsub (L.apply_mem_carrier i t)⟩
  have hf : ∀ i, Continuous (f i) := fun i => (L.contMDiff i).continuous.subtype_mk _
  have hC : ∀ i, IsConnected (range (f i)) := fun i => isConnected_range (hf i)
  have hper : ∀ i, Function.Periodic (f i) (2 * Real.pi) := fun i t =>
    Subtype.ext (L.periodic i t)
  have hCcl : ∀ i, IsClosed (range (f i)) := by
    intro i
    rw [← (hper i).image_Icc (by positivity) 0]
    exact (isCompact_Icc.image (hf i)).isClosed
  have hCd : Pairwise (Function.onFun Disjoint fun i => range (f i)) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact hij (L.injective (congrArg Subtype.val ht)).1.symm
  have hU : (⋃ i, range (f i)) = {x : F | ¬ Surface.IsPlanarAt x} := by
    ext x
    simp only [mem_iUnion, mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨i, t, rfl⟩
      exact (h2 _ (L.apply_mem_carrier i t)).not_isPlanarAt (L.apply_mem_carrier i t)
    · intro hx
      by_contra hcon
      refine hx (h1 x ⟨x.2, fun hxL => hcon ?_⟩).isPlanarAt
      obtain ⟨i, t, hit⟩ := Link.mem_carrier.1 hxL
      exact ⟨i, t, Subtype.ext hit⟩
  have key := FinitePieces.card_connectedComponents hC hCcl hCd
  rw [hU] at key
  rw [← Nat.card_fin n, ← key]
  rfl

end Knot.Link
