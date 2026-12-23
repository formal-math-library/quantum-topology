/-
The pieces of a manifold that meet its boundary, as one space.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.PathClasses
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.Proofs.Arcs

/-!
# The pieces that meet the boundary

Let `A` be a three-manifold with boundary `S`, cut along tori.  The pieces that meet `S` form one
part of `A`, which contains `S` and is injective on fundamental groups.  If tori parallel to those
of `S` are among the cutting tori, the pieces at the tori of `S` are collars, and their paths are
homotopic to paths in `S`.

## Main definitions

* `UniversalPairing.boundaryPart`: the union of the pieces that meet the boundary.
* `UniversalPairing.HasTorusCollars`: at the tori of the boundary all paths are those of `S`.

## Main results

* `UniversalPairing.injective_map_boundaryPart`: the fundamental groups of this part.
* `UniversalPairing.pieceArcs_boundaryPart`: the loops through it run through one piece.
-/

open BordismB Function NormalSurfaces.TorusUniqueness Set Topology FieldTheoryResults.UniversalPairing

open scoped Manifold

noncomputable section

namespace UniversalPairing

variable {S : ClosedOrientedManifold 2} (A : SigmaManifold S) (F : TopBandFamily A.carrier)

/-- The union of the pieces that meet the boundary. -/
def boundaryPart : Set A.carrier := ⋃ s : S.carrier, F.piece (boundaryInclusion A s)

/-- The inclusion of the boundary in the pieces that meet it. -/
def boundaryPartMap : C(S.carrier, boundaryPart A F) where
  toFun s := ⟨boundaryInclusion A s,
    mem_iUnion.2 ⟨s, F.mem_piece (boundaryInclusion_mem_cut A F s)⟩⟩
  continuous_toFun := by fun_prop

/-- The pieces at the tori of the boundary are collars: each path in them between points of the
boundary is homotopic to a path in the boundary. -/
def HasTorusCollars : Prop :=
  ∀ s t, ConnectedComponents.mk s ∉ nonTori S →
    ∀ p : FundamentalGroupoid.mk (boundaryPartMap A F s) ⟶ .mk (boundaryPartMap A F t),
      ∃ β : Path s t, pathArrow (β.map (boundaryPartMap A F).continuous) = p

variable {A F}

/-- A path in the pieces that meet the boundary stays in one piece. -/
theorem mem_piece_of_path {x y z : A.carrier} (γ : Path x y) (hγ : ∀ t, γ t ∈ boundaryPart A F)
    (hx : x ∈ F.piece z) (t) : γ t ∈ F.piece z := by
  rw [TopBandFamily.piece, connectedComponentIn_eq hx]
  refine (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩ ?_ ⟨t, rfl⟩
  rintro _ ⟨u, rfl⟩
  obtain ⟨s, hs⟩ := mem_iUnion.1 (hγ u)
  exact F.piece_subset _ hs

/-- The loops through the pieces that meet the boundary run through one piece. -/
theorem pieceArcs_boundaryPart {a : A.carrier} {s t : S.carrier}
    (g : Path a (boundaryInclusion A s)) (g' : Path a (boundaryInclusion A t)) :
    pieceArcs (boundaryPart A F) g g' = pieceArcs (F.piece (boundaryInclusion A s)) g g' := by
  ext l
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ, mem_piece_of_path γ hγ (F.mem_piece (boundaryInclusion_mem_cut A F s)), rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ, fun r => mem_iUnion.2 ⟨s, hγ r⟩, rfl⟩

/-- The pieces that meet the boundary are injective on fundamental groups. -/
theorem injective_map_boundaryPart (x : boundaryPart A F) :
    Injective (FundamentalGroup.map (inclusionMap (boundaryPart A F)) x) := by
  have := secondCountableTopology_carrier A
  obtain ⟨s, hs⟩ := mem_iUnion.1 x.2
  refine (injective_iff_map_eq_one _).2 fun c hc => ?_
  obtain ⟨γ : Path x x, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  have hγ := mem_piece_of_path (γ.map (inclusionMap (boundaryPart A F)).continuous)
    (fun t => (γ t).2) hs
  let γ' : Path (⟨x, hs⟩ : F.piece (boundaryInclusion A s)) ⟨x, hs⟩ :=
    ⟨⟨fun t => ⟨γ t, hγ t⟩, by fun_prop⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  have h1 : FundamentalGroup.fromPath (.mk γ') = 1 :=
    F.isPi1Injective_piece _ ⟨x, hs⟩ (hc.trans (map_one _).symm)
  let k : C(F.piece (boundaryInclusion A s), boundaryPart A F) :=
    ⟨fun y => ⟨y, mem_iUnion.2 ⟨s, y.2⟩⟩, by fun_prop⟩
  exact (congrArg (FundamentalGroup.map k ⟨x, hs⟩) h1).trans (map_one _)

end UniversalPairing
