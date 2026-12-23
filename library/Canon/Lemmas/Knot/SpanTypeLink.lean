/-
The topological type of a two-sided spanning surface of a link.
-/
import Canon.Lemmas.Knot.SeifertDiscParam
import Canon.Lemmas.Knot.SpanBordismLink
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.Topology.FinitePieces

/-!
# The type of a two-sided spanning surface of a link

A two-sided spanning surface of a link of `ℝ³` with `n` components (`Knot.IsOrientedSpan`) is a
compact orientable surface of some genus with `n` boundary circles: it is a surface of finite
type with some number of boundary circles (`Knot.IsOrientedSpan.exists_isOfType_of_link`), and
that number is the number of components of the link.

## Main results

* `Knot.IsOrientedSpan.eq_of_isOfType`: if the surface has type `(g, n', 0)` then `n' = n`: the
  points at which the surface is not planar are the points of the link, and the link has `n`
  connected components.
* `Knot.IsOrientedSpan.exists_isOfType_link`: the surface has type `(g, n, 0)` for some `g`.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

variable {n : ℕ}

/-- The number of boundary circles of a two-sided spanning surface of a link is the number of
components of the link: the points at which the surface is not planar are the points of the
link. -/
theorem IsOrientedSpan.eq_of_isOfType {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : IsOrientedSpan L F ν)
    {g n' : ℕ} (hF : Surface.IsOfType F g n' 0) : n' = n := by
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := hF
  have hM : ∀ x : Surface.standard g, Surface.IsPlanarAt x := fun x =>
    Surface.StandardModel.exists_chart g x
  rw [← Surface.card_connectedComponents_not_isPlanarAt_of_homeomorph (M := Surface.standard g)
    D (P : Set (Surface.standard g)) hM (fun j => (hD j).continuous)
    (fun j => (hD j).injective) hdisj P.finite_toSet hDP e]
  let f : Fin n → ℝ → F := fun i t => ⟨L i t, h.carrier_subset (L.apply_mem_carrier i t)⟩
  have hf : ∀ i, Continuous (f i) := fun i => (L.contDiff i).continuous.subtype_mk _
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
      exact (h.isSurfaceWithEdgeAt _ (L.apply_mem_carrier i t)).not_isPlanarAt
        (L.apply_mem_carrier i t)
    · intro hx
      by_contra hcon
      refine hx (h.isSurfaceAt x ⟨x.2, fun hxL => hcon ?_⟩).isPlanarAt
      obtain ⟨i, t, hit⟩ := Link.mem_carrier.1 hxL
      exact ⟨i, t, Subtype.ext hit⟩
  have key := FinitePieces.card_connectedComponents hC hCcl hCd
  rw [hU] at key
  rw [← Nat.card_fin n, ← key]
  rfl

/-- **The type of a two-sided spanning surface of a link**: a surface of some genus with one
boundary circle for each component of the link. -/
theorem IsOrientedSpan.exists_isOfType_link {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : IsOrientedSpan L F ν) :
    ∃ g : ℕ, Surface.IsOfType F g n 0 := by
  obtain ⟨g, n', hF⟩ := h.exists_isOfType_of_link
  obtain rfl := h.eq_of_isOfType hF
  exact ⟨g, hF⟩

end Knot
