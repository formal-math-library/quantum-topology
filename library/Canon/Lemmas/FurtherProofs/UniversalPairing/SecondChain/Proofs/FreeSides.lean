/-
The seen part of a manifold is bounded by free Seifert pieces in every union.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.PartTypes
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.SeenBands

/-!
# The sides of the seen part

Let `A` be cut along a least family of tori.  In a union of `A` with another manifold the tori that
do not belong to the seen part of its tree lead from the part that contains the other manifold to
free Seifert pieces.

## Main results

* `UniversalPairing.IsTorusSide.hasFreeSides`: the sides of the seen part.
-/

noncomputable section

open BordismB Function FieldTheoryResults.UniversalPairing
open Canon (TwoSidedCut)
open NormalSurfaces.TorusUniqueness (TopBandFamily)

namespace UniversalPairing.IsTorusSide

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S} {C : TwoSidedCut A.carrier}
  {p₀ : A.carrier}
  {g : ∀ k : ConnectedComponents S.carrier, Path p₀ (boundaryInclusion A (Quotient.out k))}
  (hA : IsTorusSide C g) [ConnectedSpace A.carrier] [Nonempty S.carrier]

variable {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} (h : A.IsUnionAlong B a b X i j)
  [PathConnectedSpace A.carrier] [LocallyPathConnectedSpace A.carrier] [ConnectedSpace X.carrier]
  {R : TopBandFamily A.carrier}

/-- **The sides of the seen part** in a union. -/
theorem hasFreeSides
    (hR : IsPartFamily (torusBoundary_subset_compl hA.range_subset_interior) hA.seen R)
    (hi : ∀ p, Injective (FundamentalGroup.map (unionLeft h) p))
    (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p))
    (hB : Manifold3.IsIrreducible B.carrier) (hX : IsToral X) (c : B.carrier) :
    HasFreeSides h R hi c := by
  refine ⟨isPieceVertex_of_free h hA hA.mem_cutPart_seen_iff hR.cut_eq hR.ends_eq hi hSB hB hX _,
    fun w hw => ?_⟩
  obtain ⟨d, hd, hd'⟩ := exists_isFibreVertex_of_adj h hA hA.mem_cutPart_seen_iff hR.cut_eq
    hR.ends_eq hi hSB (.refl (unionRight h c)) _ hw
  refine ⟨d, hd, ?_⟩
  have h1 := hd' (.refl (unionRight h c))
  rwa [peripheral, mulEquivOfPath_refl] at h1

end UniversalPairing.IsTorusSide
