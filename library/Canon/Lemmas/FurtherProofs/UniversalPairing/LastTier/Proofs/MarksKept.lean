/-
Common completions over the boundary keep the path classes of the outer pieces.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Assembly
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.OuterArcs
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.Proofs.ArcEquiv
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.Proofs.Uniqueness

/-!
# The marks of the outer pieces are kept

Let `A` and `B` be irreducible three-manifolds with the same boundary `S`, injective on fundamental
groups, both cut along tori so that the pieces that meet `S` in a component of higher genus are
atoroidal and those at the tori of `S` are collars.  If the path classes of these pieces between
points of `S` correspond, every common completion of the fundamental groups over `S` maps
corresponding loops to the same element, up to the elements that belong to the components of `S`.
So the transports of flat bundles along the paths in these pieces may serve as marks.

## Main results

* `UniversalPairing.ArcEquiv.apply_arcLoop`: corresponding loops in a common completion.
* `UniversalPairing.matchesArcs_of_arcEquiv`: the marks at a base point.
-/

open BordismB Function NormalSurfaces.TorusUniqueness Set FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

variable {S : ClosedOrientedManifold 2}

/-- **Every common completion keeps the correspondence of the outer pieces.** -/
theorem ArcEquiv.apply_arcLoop {A B : SigmaManifold S} [ConnectedSpace A.carrier]
    [ConnectedSpace B.carrier] {F : TopBandFamily A.carrier} {F' : TopBandFamily B.carrier}
    {a : A.carrier} {b : B.carrier} (hA : Manifold3.IsIrreducible A.carrier)
    (hB : Manifold3.IsIrreducible B.carrier)
    (hAi : ∀ s, Injective (FundamentalGroup.map (boundaryInclusion A) s))
    (hBi : ∀ s, Injective (FundamentalGroup.map (boundaryInclusion B) s))
    (hF : ∀ v : OuterPiece A F, IsGeomAtoroidal v.1)
    (hF' : ∀ v : OuterPiece B F', IsGeomAtoroidal v.1)
    (hT : HasTorusCollars A F) (hT' : HasTorusCollars B F')
    (φ : ArcEquiv (boundaryPartMap A F) (boundaryPartMap B F'))
    {j : FundamentalGroup B.carrier b →* permLimit (FundamentalGroup A.carrier a)}
    (hj : IsCompletionMap j)
    (g : ∀ c : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out c)))
    (d : ∀ c : ConnectedComponents S.carrier, Path b (boundaryInclusion B (Quotient.out c)))
    {q : ConnectedComponents S.carrier → permLimit (FundamentalGroup A.carrier a)}
    (hq : ∀ c l, j (peripheral (boundaryInclusion B) (d c) l) =
      q c * toPermLimit _ (peripheral (boundaryInclusion A) (g c) l) * (q c)⁻¹)
    (k l : ConnectedComponents S.carrier)
    (p : FundamentalGroupoid.mk (boundaryPartMap A F (Quotient.out k)) ⟶
      .mk (boundaryPartMap A F (Quotient.out l))) :
    j (arcLoop (d k) (d l) (φ.toEquiv _ _ p)) =
      q l * toPermLimit _ (arcLoop (g k) (g l) p) * (q k)⁻¹ := by
  have : Nonempty S.carrier := ⟨Quotient.out k⟩
  obtain ⟨φ', h⟩ := exists_arcEquiv hA hB hAi hBi hF hF' hT hT' hj g d hq
  rw [φ.toEquiv_eq hA hF hT φ']
  exact h k l p

/-- The groups of the components of `S` in a common completion. -/
theorem IsMarkedCompletion.apply_eq_conj {ι O Q C X Y W V : Type} {L M : ι → Type*}
    [∀ i, Group (L i)] [Group X] [Group Y] [MulAction X W] [MulAction Y V]
    {A : Marking O Q C X W} {a : ∀ i, L i →* X} {m : ∀ i, M i → W} {B : Marking O Q C Y V}
    {b : ∀ i, L i →* Y} {n : ∀ i, M i → V} {j : Y →* permLimit X} {q : ι → permLimit X}
    {β : ∀ k, V → OrbitQuotient W (permKernel X k)} (h : IsMarkedCompletion A a m B b n j q β)
    (i : ι) (c : L i) : j (b i c) = q i * toPermLimit X (a i c) * (q i)⁻¹ :=
  Subtype.ext (funext fun k => (h.isMarkedExtension k).map_hom i c)

/-- **The marks of the outer pieces are kept.**  If the arcs between components of `S` are those of
corresponding path classes of the outer pieces, all common completions match them. -/
theorem matchesArcs_of_arcEquiv {A : Bool → SigmaManifold S} [∀ x, ConnectedSpace (A x).carrier]
    (hA : ∀ x, Manifold3.IsIrreducible (A x).carrier)
    (hi : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s))
    {F : ∀ x, TopBandFamily (A x).carrier}
    (hF : ∀ x (v : OuterPiece (A x) (F x)), IsGeomAtoroidal v.1)
    (hT : ∀ x, HasTorusCollars (A x) (F x))
    (φ : ArcEquiv (boundaryPartMap (A false) (F false)) (boundaryPartMap (A true) (F true)))
    {C R : Type} {M : ConnectedComponents S.carrier → Type}
    {s t : R → ConnectedComponents S.carrier} {W : ∀ x, BasedMarks (A x) C M s t}
    {p : ∀ r, FundamentalGroupoid.mk (boundaryPartMap (A false) (F false) (Quotient.out (t r))) ⟶
      .mk (boundaryPartMap (A false) (F false) (Quotient.out (s r)))}
    (h : ∀ r, (W false).outer r = arcLoop ((W false).arc (t r)) ((W false).arc (s r)) (p r))
    (h' : ∀ r, (W true).outer r =
      arcLoop ((W true).arc (t r)) ((W true).arc (s r)) (φ.toEquiv _ _ (p r))) :
    MatchesArcs W := fun e q α e' q' α' he he' r => by
  have h1 := (ArcEquiv.refl _).apply_arcLoop (hA _) (hA _) (hi _) (hi _) (hF _) (hF _) (hT _) (hT _)
    he.isCompletionMap (W false).arc (W false).arc he.apply_eq_conj _ _ (p r)
  have h2 := φ.apply_arcLoop (hA _) (hA _) (hi _) (hi _) (hF _) (hF _) (hT _) (hT _)
    he'.isCompletionMap (W false).arc (W true).arc he'.apply_eq_conj _ _ (p r)
  rw [h', h2, h]
  refine (congrArg (fun x => (q (s r))⁻¹ * x * q (t r)) h1).trans ?_
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

end UniversalPairing
