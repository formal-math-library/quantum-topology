/-
The complex of the maximal abelian covering at another base point is that of the covering on which
the loops at this base point act through their lifts.
-/
import Canon.Lemmas.CWComplex.CircleChain
import Canon.Lemmas.Links2.CoveringBasePoint.Lifts
import Canon.Published2.CoveringBasePoint

/-!
# The complex of a covering with the group at another base point

Let `p : E → X` be a connected covering of a CW complex on which the classes of loops at `x`, and
those of loops at `y`, act through the lifts of loops.  The cellular chain complex moved from `x` to
`y` is the cellular chain complex of the covering with the group at `y`.

## Main results

* `Published2.CoveringBasePoint.chainIso`: the isomorphism of the chain complexes.
* `Published2.CoveringBasePoint.chainEquiv_basis`: the bases of lifted cells correspond.
-/

open CategoryTheory Topology Topology.CWComplex FundamentalGroup

namespace Published2.CoveringBasePoint

universe u

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]

/-- A representation pulled back along a homomorphism of groups, on the group algebra. -/
theorem asAlgebraHom_mapDomainRingHom {k G H V : Type*} [CommRing k] [Group G] [Group H]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) (σ : Representation k H V)
    (θ : H →* G) (h : ∀ g, ρ (θ g) = σ g) (r : MonoidAlgebra k H) :
    ρ.asAlgebraHom (MonoidAlgebra.mapDomainRingHom k θ r) = σ.asAlgebraHom r := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single g c =>
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      Representation.asAlgebraHom_single, Representation.asAlgebraHom_single, h]

/-- The vectors of the basis at the new base point are those of the old one. -/
theorem basis_apply [T2Space X] [CWComplex (Set.univ : Set X)] {p : E → X} {x y : X}
    [MulAction (Abelianization (FundamentalGroup X x)) E]
    (hp : IsQuotientCoveringMap p (Abelianization (FundamentalGroup X x)))
    (f : FundamentalFamily p) (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ) (γ : Path x y) (n : ℕ)
    (i : cell (Set.univ : Set X) n) : basis f hp o γ n i = f.cellularBasis hp o n i := by
  let _ : Module (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X y)))
    ((coveringCellularChainComplex hp).X n) := ((chainComplex hp γ).X n).isModule
  exact (f.cellularBasis hp o n).mapCoeffs_apply _ _ i

section Comparison

variable [PathConnectedSpace E] {p : E → X} {x y : X}
  [MulAction (Abelianization (FundamentalGroup X x)) E]
  [MulAction (Abelianization (FundamentalGroup X y)) E]
  (hp : IsQuotientCoveringMap p (Abelianization (FundamentalGroup X x)))
  (hq : IsQuotientCoveringMap p (Abelianization (FundamentalGroup X y)))
  (hx : ActsByLifts p x) (hy : ActsByLifts p y) (γ : Path x y)

variable [T2Space X] [CWComplex (Set.univ : Set X)]

include hx hy in
/-- The group rings at the two base points act in the same way on the cellular chains. -/
theorem asAlgebraHom_deckRepresentation (n : ℕ)
    (r : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X y)))
    (v : RelCWComplex.cellularChainGroup ℤ p (Set.univ : Set X) n) :
    haveI := hp.toContinuousConstSMul
    haveI := hq.toContinuousConstSMul
    (RelCWComplex.deckRepresentation ℤ (Set.univ : Set X) _
      (fun g _ => hp.map_smul g) n).asAlgebraHom (MonoidAlgebra.mapDomainRingHom ℤ
        (fundamentalGroupMulEquivOfPath γ).abelianizationCongr.symm.toMonoidHom r) v =
    (RelCWComplex.deckRepresentation ℤ (Set.univ : Set X) _
      (fun g _ => hq.map_smul g) n).asAlgebraHom r v :=
  haveI := hp.toContinuousConstSMul
  haveI := hq.toContinuousConstSMul
  congrArg (fun f => f v) (asAlgebraHom_mapDomainRingHom _ _ _
    (fun g => congrArg ModuleCat.Hom.hom (AlgebraicTopology.relativeHomology.map_congr ℤ
      (ContinuousMap.ext fun e => smul_eq hp hq hx hy γ g e) _ _ _ _ _ _ n).symm) r)

/-- The identity map of the cellular chains, from the complex moved to `y` to the complex of the
covering with the group at `y`. -/
noncomputable def chainEquiv (n : ℕ) : ((chainComplex hp γ).X n : Type u)
    ≃ₗ[MonoidAlgebra ℤ (Abelianization (FundamentalGroup X y))]
      ((coveringCellularChainComplex hq).X n : Type u) where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r v := asAlgebraHom_deckRepresentation hp hq hx hy γ n r v

/-- The bases of lifted cells correspond to each other. -/
theorem chainEquiv_basis (f : FundamentalFamily p) (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ)
    (n : ℕ) (i : cell (Set.univ : Set X) n) :
    chainEquiv hp hq hx hy γ n (basis f hp o γ n i) = f.cellularBasis hq o n i := by
  have := hp.toContinuousConstSMul
  have := hq.toContinuousConstSMul
  have h1 : f.cellularBasis hp o n i = o n i • RelCWComplex.equivariantCellClass ℤ
    (Set.univ : Set X) _ (fun g _ => hp.map_smul g) n (f.lift n i) := Module.Basis.mk_apply _ _ i
  have h2 : f.cellularBasis hq o n i = o n i • RelCWComplex.equivariantCellClass ℤ
    (Set.univ : Set X) _ (fun g _ => hq.map_smul g) n (f.lift n i) := Module.Basis.mk_apply _ _ i
  rw [basis_apply, h1, h2]
  rcases Int.units_eq_one_or (o n i) with h | h
  · rw [h, one_smul, one_smul]
    rfl
  · rw [h, Units.neg_smul, Units.neg_smul, one_smul, one_smul]
    exact map_neg (chainEquiv hp hq hx hy γ n) _

/-- The identity map of the cellular chains commutes with the differentials. -/
theorem chainEquiv_d (n : ℕ) (v : (chainComplex hp γ).X (n + 1)) :
    chainEquiv hp hq hx hy γ n (((chainComplex hp γ).d (n + 1) n).hom v) =
      ((coveringCellularChainComplex hq).d (n + 1) n).hom (chainEquiv hp hq hx hy γ (n + 1) v) := by
  have := hp.toContinuousConstSMul
  have := hq.toContinuousConstSMul
  have h1 := RelCWComplex.equivariantCellularComplex_d_hom_apply ℤ (Set.univ : Set X)
    (Abelianization (FundamentalGroup X x)) (fun g _ => hp.map_smul g) n v
  have h2 := RelCWComplex.equivariantCellularComplex_d_hom_apply ℤ (Set.univ : Set X)
    (Abelianization (FundamentalGroup X y)) (fun g _ => hq.map_smul g) n v
  exact h1.trans h2.symm

/-- The complex moved to `y` is isomorphic to the complex of the covering with the group at `y`. -/
noncomputable def chainIso : chainComplex hp γ ≅ coveringCellularChainComplex hq :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (chainEquiv hp hq hx hy γ n).toModuleIso) (by
    rintro i j rfl
    exact ModuleCat.hom_ext (LinearMap.ext fun v => (chainEquiv_d hp hq hx hy γ j v).symm))

end Comparison

end Published2.CoveringBasePoint
