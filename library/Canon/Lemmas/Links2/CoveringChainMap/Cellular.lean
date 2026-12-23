import Canon.AlgebraicTopology.CellularChain

/-!
# Cellular chains of coverings and maps of skeleta

A continuous map between the total spaces of two regular coverings of CW complexes that takes the
part over each skeleton into the part over the skeleton of the same dimension induces maps of
cellular chains. They commute with the differentials, and they are semilinear over the group rings
if the map is equivariant along a homomorphism of the groups.

## Main definitions

* `Published2.Links.cellularMap`.
-/

open AlgebraicTopology CategoryTheory Topology Topology.CWComplex Topology.RelCWComplex Set

universe u w w'

namespace Published2.Links

variable {E X E' X' : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] [TopologicalSpace E'] [TopologicalSpace X'] [T2Space X']
  [CWComplex (univ : Set X')] {p : E → X} {p' : E' → X'} {G : Type w} {G' : Type w'} [Group G]
  [Group G'] [MulAction G E] [MulAction G' E'] (hp : IsQuotientCoveringMap p G)
  (hp' : IsQuotientCoveringMap p' G') {f : C(E, E')}
  (hf : ∀ n, MapsTo f (liftedSkeletonLT p (univ : Set X) n) (liftedSkeletonLT p' (univ : Set X') n))

/-- The map of cellular `n`-chains of coverings induced by a map of the total spaces that preserves
the skeleta. -/
noncomputable def cellularMap (n : ℕ) :
    (coveringCellularChainComplex hp).X n →+ (coveringCellularChainComplex hp').X n :=
  (relativeHomology.map ℤ f (liftedSkeletonLT_subset_succ p (univ : Set X) n)
    (liftedSkeletonLT_subset_succ p' (univ : Set X') n) (hf (n + 1)) (hf n) n).hom.toAddMonoidHom

/-- The differential of the cellular chains of a covering is the cellular differential. -/
theorem coveringCellularChainComplex_d_apply (n : ℕ)
    (c : (coveringCellularChainComplex hp).X (n + 1)) :
    ((coveringCellularChainComplex hp).d (n + 1) n).hom c =
      (cellularDifferential ℤ p (univ : Set X) n).hom c := by
  unfold coveringCellularChainComplex equivariantCellularComplex
  dsimp only
  rw [ChainComplex.of_d]
  rfl

/-- The induced map of cellular chains commutes with the differentials. -/
theorem cellularMap_d (n : ℕ) (c : (coveringCellularChainComplex hp).X (n + 1)) :
    cellularMap hp hp' hf n (((coveringCellularChainComplex hp).d (n + 1) n).hom c) =
      ((coveringCellularChainComplex hp').d (n + 1) n).hom (cellularMap hp hp' hf (n + 1) c) := by
  rw [coveringCellularChainComplex_d_apply, coveringCellularChainComplex_d_apply]
  have h1 := relativeHomology.boundary_naturality ℤ f
    (liftedSkeletonLT_subset_succ p (univ : Set X) (n + 1))
    (liftedSkeletonLT_subset_succ p' (univ : Set X') (n + 1)) (hf (n + 2)) (hf (n + 1)) n
  have h2 := relativeHomology.fromAbsolute_naturality ℤ f
    (liftedSkeletonLT_subset_succ p (univ : Set X) n)
    (liftedSkeletonLT_subset_succ p' (univ : Set X') n) (hf (n + 1)) (hf n) n
  have h3 : cellularDifferential ℤ p (univ : Set X) n ≫ relativeHomology.map ℤ f _ _ (hf (n + 1))
      (hf n) n = relativeHomology.map ℤ f _ _ (hf (n + 2)) (hf (n + 1)) (n + 1) ≫
        cellularDifferential ℤ p' (univ : Set X') n :=
    (Category.assoc _ _ _).trans ((congrArg (fun f => _ ≫ f) h2).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ _) h1).trans
        (Category.assoc _ _ _))))
  exact congrArg (fun φ => φ.hom c) h3

/-- A group element acts on the cellular chains of a covering by its covering transformation. -/
theorem of_smul_coveringChain (n : ℕ) (g : G) (c : (coveringCellularChainComplex hp).X n) :
    haveI := hp.toContinuousConstSMul
    MonoidAlgebra.of ℤ G g • c =
      (deckMap ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n g).hom c := by
  have := hp.toContinuousConstSMul
  change (deckRepresentation ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n).asAlgebraHom
    (MonoidAlgebra.of ℤ G g) c = _
  rw [Representation.asAlgebraHom_of]
  rfl

/-- The map of cellular chains induced by an equivariant map is semilinear over the group rings. -/
theorem cellularMap_smul {θ : G →* G'} (hθ : ∀ (g : G) (e : E), f (g • e) = θ g • f e) (n : ℕ)
    (x : MonoidAlgebra ℤ G) (c : (coveringCellularChainComplex hp).X n) :
    cellularMap hp hp' hf n (x • c) =
      MonoidAlgebra.mapDomainRingHom ℤ θ x • cellularMap hp hp' hf n c := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    have := hp.toContinuousConstSMul
    have := hp'.toContinuousConstSMul
    rw [of_smul_coveringChain, show MonoidAlgebra.mapDomainRingHom ℤ θ (MonoidAlgebra.of ℤ G g) =
      MonoidAlgebra.of ℤ G' (θ g) by simp, of_smul_coveringChain]
    have h1 : f.comp (smulMap G g) = (smulMap G' (θ g)).comp f := by
      ext e
      exact hθ g e
    have hm : ∀ n, MapsTo ((smulMap G' (θ g)).comp f) (liftedSkeletonLT p (univ : Set X) n)
        (liftedSkeletonLT p' (univ : Set X') n) := fun n =>
      (mapsTo_smul_liftedSkeletonLT _ G' (fun g _ => hp'.map_smul g) (θ g) n).comp (hf n)
    have h2 : deckMap ℤ (univ : Set X) G (fun g _ => hp.map_smul g) n g ≫
        relativeHomology.map ℤ f _ _ (hf (n + 1)) (hf n) n =
          relativeHomology.map ℤ f _ _ (hf (n + 1)) (hf n) n ≫
            deckMap ℤ (univ : Set X') G' (fun g _ => hp'.map_smul g) n (θ g) :=
      (relativeHomology.map_comp ℤ _ _ _ _ _ _ _ _ _ n).symm.trans
        ((relativeHomology.map_congr ℤ h1 _ _ _ _ (hm (n + 1)) (hm n) n).trans
          (relativeHomology.map_comp ℤ _ _ _ _ _ _ _ _ _ n))
    exact congrArg (fun φ => φ.hom c) h2
  | add x y hx hy => rw [add_smul, map_add, hx, hy, map_add, add_smul]
  | smul r x hx => rw [smul_assoc, map_zsmul, hx, map_zsmul, smul_assoc]

end Published2.Links
