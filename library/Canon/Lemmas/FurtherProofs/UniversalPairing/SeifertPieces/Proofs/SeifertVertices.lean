/-
Isomorphisms of the groups of the Seifert vertices of two three-manifolds over a surface.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.SeifertVertices
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.EdgeMatching
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.VertexAssembly
import Canon.Lemmas.FurtherProofs.UniversalPairing.VisibleTorus.Proofs.Side

/-!
# The Seifert vertices of two three-manifolds over a surface

Two irreducible three-manifolds have the same incompressible boundary and are cut along tori.  The
Seifert vertices of their trees and their exceptional fibres are points and pieces with a common
completion.  If the fibre of a Seifert vertex of the second manifold does not move into the
boundary, let there be a piece that knows the invariants of the vertex.  Then the groups of all
Seifert vertices of the first manifold have isomorphisms that respect the matching.

## Main results

* `UniversalPairing.IsTorusSide.seesLargePrimes`: quotients of the vertex groups at large primes.
* `UniversalPairing.IsTorusSide.exists_respectsMatching_of_isSeifertVertex`: the isomorphisms.
-/

noncomputable section

open Set Function Topology MulAction FieldTheoryResults.UniversalPairing
open BordismB (SigmaManifold)
open scoped Manifold ContDiff
open Canon (Piece TwoSidedCut)

namespace UniversalPairing

namespace IsTorusSide

/-- **Quotients of the vertex groups** at large primes are seen by the whole group. -/
theorem seesLargePrimes {S : BordismB.ClosedOrientedManifold 2} {A : SigmaManifold S}
    {C : TwoSidedCut A.carrier} {a : A.carrier} {ι : Type*} {s : ι → S.carrier}
    {g : ∀ k, Path a (boundaryInclusion A (s k))} [ConnectedSpace A.carrier] [Nonempty S.carrier]
    (h : IsTorusSide C g) (v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) :
    SeesLargePrimes (FundamentalGroup A.carrier a) h.tree v := by
  have := h.infinite
  have := secondCountableTopology_carrier A
  have hT := h.isTorusTree
  have := hT.finite_orbits
  exact seesLargePrimes_of_isPowerSubgroup hT.isTree (fun x _ _ => hT.smul_adj x)
    (fun x _ _ h => hT.smul_ne x h) hT.exists_finite_edges (h.isLeastCut.eventually_isPowerSubgroup
      ⟨A.orientation⟩ h.isIrreducible h.isPi1Injective nonempty_boundary) v

variable {S : BordismB.ClosedOrientedManifold 2} {A B : SigmaManifold S} {C : TwoSidedCut A.carrier}
  {D : TwoSidedCut B.carrier} {a : A.carrier} {b : B.carrier}
  {g : ∀ k : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out k))}
  {d : ∀ k : ConnectedComponents S.carrier, Path b (boundaryInclusion B (Quotient.out k))}
  [ConnectedSpace A.carrier] [ConnectedSpace B.carrier] [Nonempty S.carrier] {Λ : Type}
  {O Q : Λ → Type} {K W W' : Type} {P P' : Λ → Type} [MulAction (FundamentalGroup A.carrier a) W]
  [MulAction (FundamentalGroup B.carrier b) W']
  [∀ l, MulAction (FundamentalGroup A.carrier a) (P l)]
  [∀ l, MulAction (FundamentalGroup B.carrier b) (P' l)]
  {U : PieceMarking O Q K (FundamentalGroup A.carrier a) W P}
  {U' : PieceMarking O Q K (FundamentalGroup B.carrier b) W' P'}
  {M : ConnectedComponents S.carrier → Type} {m : ∀ k, M k → W ⊕ Σ l, P l}
  {n : ∀ k, M k → W' ⊕ Σ l, P' l}
  {j : FundamentalGroup B.carrier b →* permLimit (FundamentalGroup A.carrier a)}
  {q : ConnectedComponents S.carrier → permLimit (FundamentalGroup A.carrier a)}
  {β : ∀ k, (W' ⊕ Σ l, P' l) →
    OrbitQuotient (W ⊕ Σ l, P l) (permKernel (FundamentalGroup A.carrier a) k)}
  {c : K} {κ : Λ} {o : O κ} {r : Q κ}
  {ν : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier) → W}
  {ν' : Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier) → W'}

/-- **Isomorphisms of the groups of all Seifert vertices** that respect the matching.  A vertex of
the second tree whose fibre is not visible in the boundary needs a typed piece. -/
theorem exists_respectsMatching_of_isSeifertVertex
    [Finite (orbitRel.Quotient (FundamentalGroup A.carrier a) (W ⊕ Σ l, P l))]
    (hA : IsTorusSide C g) (hB : IsTorusSide D d)
    (h : IsMarkedCompletion U.total (fun k => peripheral (boundaryInclusion A) (g k)) m U'.total
      (fun k => peripheral (boundaryInclusion B) (d k)) n j q β)
    (hν : IsSeifertMarking U c o r hA.tree hA.inner ν)
    (hν' : IsSeifertMarking U' c o r hB.tree hB.inner ν')
    (hex : ∀ c, hA.tree.Adj c.1 c.2 → ∃ e p, MatchesDarts j hA.tree hB.tree
      (hA.Matches hB j q β (fun v => .inl (ν v)) fun v => .inl (ν' v)) c e p)
    (hex' : ∀ e, hB.tree.Adj e.1 e.2 → ∃ c p, MatchesDarts j hA.tree hB.tree
      (hA.Matches hB j q β (fun v => .inl (ν v)) fun v => .inl (ν' v)) c e p)
    {v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)} (hv : v ∈ hA.inner)
    {t : FundamentalGroup A.carrier a} (ht : IsSeifertVertex hA.tree v t)
    (htype : ∀ v' p, hA.Matches hB j q β (fun v => .inl (ν v)) (fun v => .inl (ν' v)) v v' p →
      ∀ t : FundamentalGroup B.carrier b, IsSeifertVertex hB.tree v' t →
        (∀ e : Piece b (range (boundaryInclusion B)),
          ¬ (PowerClass.mk t).Meets (stabilizer (FundamentalGroup B.carrier b) e)) →
            HasTypedPiece U U' hA.tree hB.tree {v} ν ν' v') :
    ∃ (v' : Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier))
      (φ : stabilizer (FundamentalGroup A.carrier a) v ≃*
        stabilizer (FundamentalGroup B.carrier b) v'),
      RespectsMatching (toPermLimit (FundamentalGroup A.carrier a)) j hA.tree
        (MatchesDarts j hA.tree hB.tree
          (hA.Matches hB j q β (fun v => .inl (ν v)) fun v => .inl (ν' v))) φ := by
  have := residuallyFinite_of_isIrreducible_carrier hA.isIrreducible a
  have := residuallyFinite_of_isIrreducible_carrier hB.isIrreducible b
  have := secondCountableTopology_carrier A
  have := ChartedSpace.fundamentalGroup_fg_of_modelWithCorners
    (modelWithCornersEuclideanHalfSpace 3) A.carrier a
  have hV := hA.isVertexMatching hB h hν.isVertexMark.inl hν'.isVertexMark.inl
  refine h.exists_respectsMatching_of_isSeifertVertex hν hν' hV (hA.isDartMatching hB hV hex')
    (fun x _ _ => hA.isTorusTree.smul_adj x) (fun y _ _ => hB.isTorusTree.smul_adj y) hex hex'
    subset_union_left (fun {v v' p} hv => ?_) hA.seesLargePrimes hB.seesLargePrimes
    hv ht fun v' p hp t ht => ?_
  · refine ⟨fun h => ?_, fun h => .inl (.inl ⟨hv, h⟩)⟩
    rcases h with (h | ⟨k, x, _, hx, -⟩) | h
    exacts [h.2, (hv.1 ⟨k, x, hx⟩).elim, (h.1 (.inl hv)).elim]
  · by_cases he : ∃ e : Piece b (range (boundaryInclusion B)),
        (PowerClass.mk t).Meets (stabilizer (FundamentalGroup B.carrier b) e)
    · exact .inl (he.elim fun e => hB.exists_seesTorus ht)
    · exact .inr (htype v' p hp t ht (not_exists.1 he))

end IsTorusSide

end UniversalPairing
