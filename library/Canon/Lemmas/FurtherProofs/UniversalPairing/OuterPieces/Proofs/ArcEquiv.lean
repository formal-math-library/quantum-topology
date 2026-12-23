/-
The path classes of the outer pieces of two manifolds with the same flat bundles.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.Proofs.BoundaryPart
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.Proofs.Conclusion

/-!
# The path classes of the outer pieces

Let `A` and `B` be irreducible three-manifolds with the same boundary `S`, injective on fundamental
groups, both cut along tori so that the pieces that meet `S` in a component of higher genus are
atoroidal and those at the tori of `S` are collars.  If the fundamental groups of `A` and `B` have a
common completion in which the groups of the components of `S` are conjugate, the classes of the
paths between points of `S` in the pieces of `A` that meet `S` correspond to those of `B`.

## Main results

* `UniversalPairing.exists_arcEquiv`: the correspondence of the path classes.
-/

open BordismB Function NormalSurfaces.TorusUniqueness Set Topology FieldTheoryResults.UniversalPairing

open scoped Manifold

noncomputable section

namespace UniversalPairing

variable {S : BordismB.ClosedOrientedManifold 2} [Nonempty S.carrier] {A B : SigmaManifold S}
  [ConnectedSpace A.carrier] [ConnectedSpace B.carrier]
  {F : TopBandFamily A.carrier} {F' : TopBandFamily B.carrier} {a : A.carrier} {b : B.carrier}

/-- **The path classes of the outer pieces of two manifolds with the same flat bundles
correspond**, by conjugation in the common completion of the fundamental groups. -/
theorem exists_arcEquiv (hA : Manifold3.IsIrreducible A.carrier)
    (hB : Manifold3.IsIrreducible B.carrier)
    (hAi : ∀ s, Injective (FundamentalGroup.map (boundaryInclusion A) s))
    (hBi : ∀ s, Injective (FundamentalGroup.map (boundaryInclusion B) s))
    (hF : ∀ v : OuterPiece A F, IsGeomAtoroidal v.1)
    (hF' : ∀ v : OuterPiece B F', IsGeomAtoroidal v.1)
    (hT : HasTorusCollars A F) (hT' : HasTorusCollars B F')
    {j : FundamentalGroup B.carrier b →* permLimit (FundamentalGroup A.carrier a)}
    (hj : IsCompletionMap j)
    (g : ∀ c : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out c)))
    (d : ∀ c : ConnectedComponents S.carrier, Path b (boundaryInclusion B (Quotient.out c)))
    {q : ConnectedComponents S.carrier → permLimit (FundamentalGroup A.carrier a)}
    (hq : ∀ c l, j (peripheral (boundaryInclusion B) (d c) l) =
      q c * toPermLimit _ (peripheral (boundaryInclusion A) (g c) l) * (q c)⁻¹) :
    ∃ φ : ArcEquiv (boundaryPartMap A F) (boundaryPartMap B F'), ∀ k l p,
      j (arcLoop (d k) (d l) (φ.toEquiv _ _ p)) =
        q l * toPermLimit _ (arcLoop (g k) (g l) p) * (q k)⁻¹ := by
  have hloc := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) S.carrier
  have := residuallyFinite_of_isIrreducible_carrier hA a
  have := residuallyFinite_of_isIrreducible_carrier hB b
  have hi : Injective (toPermLimit (FundamentalGroup A.carrier a)) :=
    isCompletionMap_toPermLimit.injective
  have hmk (k : ConnectedComponents S.carrier) :
      ConnectedComponents.mk (Quotient.out k) = k := Quotient.out_eq k
  have hJ (s t : S.carrier) : Joined s t ↔ (s : ConnectedComponents S.carrier) = t := by
    rw [← connectedComponent_eq_iff_joined, ConnectedComponents.coe_eq_coe]
  have ho (s : S.carrier) : ∃ k : ConnectedComponents S.carrier, Joined (Quotient.out k) s :=
    ⟨ConnectedComponents.mk s, (hJ _ _).2 (hmk _)⟩
  have ho' (k l : ConnectedComponents S.carrier)
      (h : Joined (Quotient.out k) (Quotient.out l)) : k = l := by
    rwa [hJ, hmk, hmk] at h
  refine exists_arcEquiv_of_pieceArcs (σ := boundaryPartMap A F) (σ' := boundaryPartMap B F')
    (o := Quotient.out) (g := g) (d := d) ho ho' hi hj.injective injective_map_boundaryPart
    injective_map_boundaryPart hq fun k l p => ?_
  by_cases h : k ∈ nonTori S ∧ l ∈ nonTori S
  · have h1 := mem_image_outerPiece_iff hA hB hAi hBi hF hF' hj g d hq ⟨k, h.1⟩ ⟨l, h.2⟩ p
    rwa [← pieceArcs_boundaryPart, ← pieceArcs_boundaryPart] at h1
  · have hS {A : SigmaManifold S} {F : TopBandFamily A.carrier} (hT : HasTorusCollars A F)
        (p : FundamentalGroupoid.mk (boundaryPartMap A F (Quotient.out k)) ⟶
          .mk (boundaryPartMap A F (Quotient.out l))) :
        ∃ β : Path _ _, pathArrow (β.map (boundaryPartMap A F).continuous) = p := by
      rcases not_and_or.1 h with h | h
      · exact hT _ _ (fun h' => h (hmk k ▸ h')) p
      · exact exists_pathArrow_eq (hT _ _ fun h' => h (hmk l ▸ h')) p
    refine ⟨fun hp => mem_image_pieceArcs (σ := boundaryPartMap A F) (σ' := boundaryPartMap B F')
      (o := Quotient.out) ho' hq (hS hT) hp, fun hp => ?_⟩
    have h1 := mem_image_pieceArcs (σ := boundaryPartMap B F') (σ' := boundaryPartMap A F)
      (o := Quotient.out) (g := d) (d := g) (j := toPermLimit (FundamentalGroup A.carrier a))
      (q := fun k => (q k)⁻¹) ho' (fun k l => ?_) (hS hT') hp
    · simpa [mul_assoc] using h1
    · refine Eq.trans ?_ (congrArg (fun x => (q k)⁻¹ * x * (q k)⁻¹⁻¹) (hq k l)).symm
      simp only [mul_assoc, inv_mul_cancel_left, inv_inv, inv_mul_cancel, mul_one]
      rfl

end UniversalPairing
