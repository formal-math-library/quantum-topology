/-
The bands that bound the seen part of a tree of tori.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.FreeTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.SeenPart

/-!
# The bands that bound the seen part

A three-manifold with boundary is cut along a least family of tori.  The bands that bound the seen
part belong to the tori with a free piece on one of their sides.  So the free pieces are the
vertices of fibre classes in every closed union.

## Main results

* `UniversalPairing.IsTorusSide.mem_cutPart_seen_iff`: the tori of these bands.
* `UniversalPairing.IsTorusSide.isClassVertex`: the free pieces.
-/

noncomputable section

open Function MulAction Set BordismB FieldTheoryResults.UniversalPairing
open scoped Manifold
open Canon (Piece TwoSidedCut)

namespace UniversalPairing.IsTorusSide

variable {S : BordismB.ClosedOrientedManifold 2} [Nonempty S.carrier] {A B : SigmaManifold S}
  [ConnectedSpace A.carrier] {C : TwoSidedCut A.carrier} {p : A.carrier}
  {g : ∀ k : ConnectedComponents S.carrier, Path p (boundaryInclusion A (Quotient.out k))}
  (hA : IsTorusSide C g)
include hA

/-- **The tori off the seen part** are those with a free piece on one of their sides. -/
theorem mem_cutPart_seen_iff {y : A.carrier} (hy : y ∈ C.surface)
    (q : Path.Homotopic.Quotient p y) :
    y ∈ cutPart C (hA.seen.comap Sum.inl) ↔
      .inl (C.minus (Piece.of hy q)) ∈ hA.freeVertices ∨
        .inl (C.plus (Piece.of hy q)) ∈ hA.freeVertices := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) A.carrier
  have : PathConnectedSpace A.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hadj : hA.tree.Adj (.inl (C.minus (Piece.of hy q))) (.inl (C.plus (Piece.of hy q))) :=
    C.adj_ends (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3)) (Piece.of hy q)
  rw [mem_cutPart_iff (fun x _ _ h => hA.seen_smul x h) (.refl hy) hy q]
  refine ⟨fun h => ?_, fun h h1 => h.elim h1.2.1 h1.2.2⟩
  by_contra! h1
  exact h ⟨hadj, h1⟩

/-- **The free vertices are the vertices of fibre classes** of every toral union. -/
theorem isClassVertex {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
    {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
    {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} (h : A.IsUnionAlong B a b X i j)
    (hB : Manifold3.IsIrreducible B.carrier)
    (hinj : ∀ s, Injective (FundamentalGroup.map (boundaryInclusion B) s)) (hX : IsToral X)
    {v : Piece p C.surfaceᶜ ⊕ Piece p (torusBoundary A.carrier)} (hv : v ∈ hA.freeVertices)
    {t : FundamentalGroup A.carrier p} (ht : IsSeifertVertex hA.tree v t) :
    IsClassVertex hA.tree v (FundamentalGroup.map (unionLeft h) p)
      (.mk (FundamentalGroup.map (unionLeft h) p t)) := by
  have := hX.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) A.carrier
  have : PathConnectedSpace A.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨F, hF⟩ := hA.exists_isPartFamily_seen
  have key := isClassVertex_of_free h hA hA.mem_cutPart_seen_iff hF.cut_eq hF.ends_eq hinj hB hX hv
    ht (Path.refl (unionLeft h p))
  have hp : peripheral (unionLeft h) (Path.refl (unionLeft h p)) =
      FundamentalGroup.map (unionLeft h) p := by
    rw [peripheral, mulEquivOfPath_refl]
    rfl
  rwa [hp] at key

end UniversalPairing.IsTorusSide
