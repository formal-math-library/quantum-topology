/-
The outer pieces of two manifolds with the same flat bundles agree.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.BoundaryClass.Degree
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.CommonCompletion
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.Proofs.Haken
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.Proofs.Detection
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.Proofs.OuterFamily

/-!
# The outer pieces in the common completion

Let `A` and `B` be irreducible three-manifolds with the same boundary `S`, injective on fundamental
groups, both cut along tori so that the pieces which meet `S` in a component that is no torus are
atoroidal.  If every finite group has as many flat bundles with given restriction to `S` on `A` as
on `B`, the two fundamental groups have a common profinite completion in which the groups of the
components of `S` are conjugate.  Then the loops through such a piece of `A`, along arcs to two
components of `S`, are conjugate to those through the corresponding piece of `B`, by the same
elements of the completion.

The proof counts cocycles of the two groups with values in the functions on finite quotients: those
of an outer piece, restricted to the boundary, are almost all isotropic for the pairing on `S`, and
two pieces that do not agree would give too many.

## Main results

* `UniversalPairing.mem_image_outerPiece_iff`: the outer pieces agree.
-/

open BordismB Canon.ProfiniteBoundary Filter Function NormalSurfaces.TorusUniqueness Set Topology
  FieldTheoryResults.UniversalPairing

open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

variable {S : BordismB.ClosedOrientedManifold 2} [Nonempty S.carrier] {A B : SigmaManifold S}
  [ConnectedSpace A.carrier] [ConnectedSpace B.carrier]
  {F : TopBandFamily A.carrier} {F' : TopBandFamily B.carrier} {a : A.carrier} {b : B.carrier}

/-- The outer pieces agree in the common completion, for arcs through these pieces. -/
theorem mem_pieceHom_range_iff (hA : Manifold3.IsIrreducible A.carrier)
    (hB : Manifold3.IsIrreducible B.carrier)
    (hAi : ∀ s, Injective (FundamentalGroup.map (boundaryInclusion A) s))
    (hBi : ∀ s, Injective (FundamentalGroup.map (boundaryInclusion B) s))
    (hF : ∀ v : OuterPiece A F, IsGeomAtoroidal v.1)
    (hF' : ∀ v : OuterPiece B F', IsGeomAtoroidal v.1)
    {j : FundamentalGroup B.carrier b →* permLimit (FundamentalGroup A.carrier a)}
    (hj : IsCompletionMap j)
    {g : ∀ c : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out c))}
    {d : ∀ c : ConnectedComponents S.carrier, Path b (boundaryInclusion B (Quotient.out c))}
    {q : ConnectedComponents S.carrier → permLimit (FundamentalGroup A.carrier a)}
    (hq : ∀ c l, j (peripheral (boundaryInclusion B) (d c) l) =
      q c * toPermLimit _ (peripheral (boundaryInclusion A) (g c) l) * (q c)⁻¹)
    (Γ : OuterArcs A F a) (Δ : OuterArcs B F' b) (hΓ : ∀ i : nonTori S, g i = Γ.toSurface i)
    (hΔ : ∀ i : nonTori S, d i = Δ.toSurface i) (i k : nonTori S) :
    (outerPiece A F i = outerPiece A F k ↔ outerPiece B F' i = outerPiece B F' k) ∧
      (outerPiece A F i = outerPiece A F k → ∀ p,
        p ∈ ((toPermLimit _).comp (Γ.pieceHom (outerPiece A F i))).range ↔
          q i * p * (q k)⁻¹ ∈ (j.comp (Δ.pieceHom (outerPiece B F' i))).range) := by
  have hloc := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) S.carrier
  have hfin : Finite (ConnectedComponents S.carrier) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents S.carrier)
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) A.carrier
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) B.carrier
  have := fg_fundamentalGroup A a
  have := fg_fundamentalGroup B b
  have := residuallyFinite_of_isIrreducible_carrier hA a
  have := residuallyFinite_of_isIrreducible_carrier hB b
  have hfinite (k : ℕ) : Fintype (FundamentalGroup A.carrier a ⧸ permKernel _ k) :=
    Fintype.ofFinite _
  have hπ : ∀ p ≠ 1, ∀ᶠ k in atTop, permProj (FundamentalGroup A.carrier a) k p ≠ 1 :=
    fun p hp => eventually_atTop.2 (exists_forall_permProj_ne_one hp)
  have hi : Injective (toPermLimit (FundamentalGroup A.carrier a)) :=
    isCompletionMap_toPermLimit.injective
  obtain ⟨z, hz, hz', hb⟩ := exists_boundaryCycles (S := S) (s := Quotient.out) Quotient.out_eq
  exact mem_range_iff_of_isOuterFamily hπ hq
    (fun k z => isRestriction_iff isCompletionMap_toPermLimit hj hq k z) hz (hb A a g) (hb B b d)
    (isOuterFamily_pieceHom hπ hi Γ hAi hΓ) (isOuterFamily_pieceHom hπ hj.injective Δ hBi hΔ)
    (fun v => hi.comp (peripheral_outerPiece_injective (Γ.arc v)))
    (fun v => hj.injective.comp (peripheral_outerPiece_injective (Δ.arc v)))
    (fun v _ => detectsStableSets_componentHom hA hAi (hF v) Γ hz')
    (fun v _ => detectsStableSets_componentHom hB hBi (hF' v) Δ hz') i k

/-- **The outer pieces of two manifolds with the same flat bundles agree** in the common profinite
completion of their fundamental groups. -/
theorem mem_image_outerPiece_iff (hA : Manifold3.IsIrreducible A.carrier)
    (hB : Manifold3.IsIrreducible B.carrier)
    (hAi : ∀ s, Injective (FundamentalGroup.map (boundaryInclusion A) s))
    (hBi : ∀ s, Injective (FundamentalGroup.map (boundaryInclusion B) s))
    (hF : ∀ v : OuterPiece A F, IsGeomAtoroidal v.1)
    (hF' : ∀ v : OuterPiece B F', IsGeomAtoroidal v.1)
    {j : FundamentalGroup B.carrier b →* permLimit (FundamentalGroup A.carrier a)}
    (hj : IsCompletionMap j)
    (g : ∀ c : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out c)))
    (d : ∀ c : ConnectedComponents S.carrier, Path b (boundaryInclusion B (Quotient.out c)))
    {q : ConnectedComponents S.carrier → permLimit (FundamentalGroup A.carrier a)}
    (hq : ∀ c l, j (peripheral (boundaryInclusion B) (d c) l) =
      q c * toPermLimit _ (peripheral (boundaryInclusion A) (g c) l) * (q c)⁻¹)
    (i k : nonTori S) (p : permLimit (FundamentalGroup A.carrier a)) :
    p ∈ toPermLimit _ '' pieceArcs (outerPiece A F i).1 (g i) (g k) ↔
      q k * p * (q i)⁻¹ ∈ j '' pieceArcs (outerPiece B F' i).1 (d i) (d k) := by
  classical
  obtain ⟨Γ⟩ := OuterArcs.nonempty A F a
  obtain ⟨Δ⟩ := OuterArcs.nonempty B F' b
  let g' (c : ConnectedComponents S.carrier) : Path a (boundaryInclusion A (Quotient.out c)) :=
    if h : c ∈ nonTori S then Γ.toSurface ⟨c, h⟩ else g c
  let d' (c : ConnectedComponents S.carrier) : Path b (boundaryInclusion B (Quotient.out c)) :=
    if h : c ∈ nonTori S then Δ.toSurface ⟨c, h⟩ else d c
  have hg (i : nonTori S) : g' i = Γ.toSurface i := dif_pos i.2
  have hd (i : nonTori S) : d' i = Δ.toSurface i := dif_pos i.2
  obtain ⟨r, hr, H⟩ := exists_conj_of_arcs (toPermLimit _) j g g' d d' q hq
  refine H _ _ i k (fun p => ?_) p
  obtain ⟨h1, h2⟩ := mem_pieceHom_range_iff hA hB hAi hBi hF hF' hj hr Γ Δ hg hd k i
  rw [hg, hg, hd, hd, Γ.mem_image_pieceArcs_toSurface, Δ.mem_image_pieceArcs_toSurface, ← h1]
  refine and_congr_right fun h => ?_
  rw [← h, ← h1.1 h]
  exact h2 h p

end UniversalPairing
