import Canon.Lemmas.Links2.Proofs.Sutured.Piece
import Canon.Lemmas.Topology.SuperlevelComponent
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Basic
import Canon.Published2.SuturedManifold.Decorated

/-!
# Pieces and the official decorated sutured manifolds

Some sutures of a piece `Canon.Sutured.Piece N` are marked as sutures to be filled. They are the
distinguished sutures of an official decorated sutured manifold: every piece in an oriented manifold
is a copy of such a manifold without tori, and every connected one is a copy of a piece.

The record `Canon.Sutured.Pattern N` lists the sets of a piece: the piece, its edge, the sutures and
those to be filled. The pattern of a piece consists of the images of these parts of the decorated
sutured manifold. A pattern is also used for a piece with corners, which a smooth manifold has not.

## Main results

* `Published2.Links.Sutured.exists_decorated`, `Published2.Links.Sutured.exists_piece_of_decorated`
* `Published2.Links.Sutured.pattern_eq`
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Published2.Links.Sutured

open _root_.Sutured Published2.SuturedManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- Every suture is a component of the union of the sutures. -/
theorem connectedComponentIn_sutures (γ : _root_.Sutured.SuturedManifold o) (i : Fin γ.numAnnuli)
    (z : Circle) : connectedComponentIn (sutures γ) (γ.suture i z) = range (γ.suture i) := by
  have hcont : ∀ j, Continuous (γ.suture j) := fun j =>
    (γ.collar j).contMDiff.continuous.comp (Continuous.prodMk_left 0)
  have hsub : range (γ.suture i) ⊆ sutures γ := subset_iUnion (fun j => range (γ.suture j)) i
  refine Subset.antisymm (fun x hx => ?_) ((isPreconnected_range
    (hcont i)).subset_connectedComponentIn (mem_range_self z) hsub)
  by_contra hxi
  have hcl : ∀ j, IsClosed (range (γ.suture j)) := fun j => (isCompact_range (hcont j)).isClosed
  obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
    (range (γ.suture i)) (⋃ j ∈ ({i}ᶜ : Set (Fin γ.numAnnuli)), range (γ.suture j)) (hcl i)
    ((toFinite _).isClosed_biUnion fun j _ => hcl j) (fun y hy => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hy)
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (mem_biUnion hji hj))
    ⟨_, mem_connectedComponentIn (hsub (mem_range_self z)), mem_range_self z⟩
    (by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hx)
      exact ⟨x, hx, mem_biUnion (fun hji => hxi (hji ▸ hj)) hj⟩)
  obtain ⟨j, hj, w, rfl⟩ := mem_iUnion₂.1 hy'
  obtain ⟨w', hw'⟩ := hy
  exact Set.disjoint_left.1 (γ.collar_disjoint hj) (mem_range_self (w, 0)) ⟨(w', 0), hw'⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- **A piece is a decorated sutured manifold.** Every piece in an oriented manifold is the copy of
an official connected decorated sutured manifold without tori; the sutures that are to be filled are
the distinguished ones. -/
theorem exists_decorated [T2Space N] [SigmaCompactSpace N] (o₀ : Manifold.Orientation (𝓡 3) N)
    (P : Canon.Sutured.Piece N) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M) (_ : T2Space M)
      (o : Manifold.Orientation (𝓡∂ 3) M) (γ : DecoratedSuturedManifold o) (e : M → N),
      γ.IsSideCopy o₀ P.height P.sign e ∧ ConnectedSpace M ∧
        e '' ⋃ i ∈ γ.uSutures, range (γ.suture i) = P.filled := by
  obtain ⟨M, i₁, i₂, i₃, i₄, i₅, o, γ, e, hc, hM, hs, -⟩ := exists_suturedManifold o₀ P
  refine ⟨M, i₁, i₂, i₃, i₄, i₅, o,
    { γ with uSutures := {i | e '' range (γ.suture i) ⊆ P.filled} }, e, hc, hM,
    Subset.antisymm ?_ fun y hy => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
    exact hi (mem_image_of_mem e hx)
  · obtain ⟨x, hx, rfl⟩ := hs.superset (P.filled_subset hy)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    refine mem_image_of_mem e (mem_biUnion (x := i) ?_ hi)
    have hcont : Continuous (γ.suture i) :=
      (γ.collar i).contMDiff.continuous.comp (Continuous.prodMk_left 0)
    refine Subset.trans ?_ (P.filled_components _ hy)
    refine ((isPreconnected_range hcont).image e
      hc.contMDiff.continuous.continuousOn).subset_connectedComponentIn (mem_image_of_mem e hi) ?_
    exact (image_mono (subset_iUnion (fun j => range (γ.suture j)) i)).trans hs.subset

/-- **A decorated sutured manifold is a piece.** Every official connected decorated sutured manifold
without tori is the copy of a piece in an oriented manifold; the distinguished sutures are those
that are to be filled. -/
theorem exists_piece_of_decorated [ConnectedSpace M] (γ : DecoratedSuturedManifold o)
    (hT : γ.tori = ∅) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (o₀ : Manifold.Orientation (𝓡 3) N) (P : Canon.Sutured.Piece N) (e : M → N),
      γ.IsSideCopy o₀ P.height P.sign e ∧
        e '' ⋃ i ∈ γ.uSutures, range (γ.suture i) = P.filled := by
  obtain ⟨N, i₁, i₂, i₃, i₄, i₅, o₀, P, e, hc, -, hs, -⟩ := exists_piece γ.toSuturedManifold hT
  have hsub : (⋃ i ∈ γ.uSutures, range (γ.suture i)) ⊆ sutures γ.toSuturedManifold :=
    iUnion₂_subset fun i _ => subset_iUnion (fun j => range (γ.suture j)) i
  refine ⟨N, i₁, i₂, i₃, i₄, i₅, o₀,
    { P with
      filled := e '' ⋃ i ∈ γ.uSutures, range (γ.suture i)
      filled_subset := (image_mono hsub).trans hs.subset
      filled_components := ?_ }, e, hc, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, hi, z, rfl⟩ := mem_iUnion₂.1 hx
  rw [show {y | P.height y = 0 ∧ P.sign y = 0} = e '' sutures γ.toSuturedManifold from hs.symm,
    ← hc.isEmbedding.image_connectedComponentIn_eq, connectedComponentIn_sutures]
  exact image_mono (subset_biUnion_of_mem (u := fun j => range (γ.suture j)) hi)

/-- The pattern of a piece consists of the images of the parts of the official decorated sutured
manifold of which the piece is a copy. -/
theorem pattern_eq {o₀ : Manifold.Orientation (𝓡 3) N} {P : Canon.Sutured.Piece N}
    {γ : DecoratedSuturedManifold o} {e : M → N} (hc : γ.IsSideCopy o₀ P.height P.sign e)
    (hf : e '' ⋃ i ∈ γ.uSutures, range (γ.suture i) = P.filled) :
    P.pattern = ⟨range e, e '' (𝓡∂ 3).boundary M, e '' sutures γ.toSuturedManifold,
      e '' ⋃ i ∈ γ.uSutures, range (γ.suture i)⟩ := by
  rw [hf, hc.range_eq, hc.image_boundary, image_sutures hc]
  rfl

end Published2.Links.Sutured

end
