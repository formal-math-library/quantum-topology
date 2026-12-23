import Canon.Lemmas.Links2.CoveringBasePoint
import Canon.Lemmas.Links2.Proofs.Torsion.CellularComplex
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.BasePoint

/-!
# The cellular chain complex of the maximal abelian covering at another base point

The proofs about the torsion have the cellular chain complex of the maximal abelian covering as
matrices over the group ring of the abelianised fundamental group at a base point.  A path to
another base point carries the entries of the matrices to the group ring at this point.  The result
is the official complex at the new base point, with its basis of lifted cells.

## Main results

* `Published2.Links.Torsion.changeBasePointIso`: the isomorphism of the complexes.
* `Published2.Links.Torsion.changeBasePointIso_single`: it respects the bases of lifted cells.
-/

open CategoryTheory Set Topology Topology.CWComplex

noncomputable section

namespace Published2.Links.Torsion

universe u

/-- Restriction of scalars along a left inverse `g` of `f` maps the matrix of a differential
along `f`. -/
private theorem restrictScalars_d {R S : Type u} [CommRing R] [CommRing S] {f : R →+* S}
    {g : S →+* R} (hg : ∀ r, g (f r) = r) {C : ChainComplex (ModuleCat.{u} R) ℕ} {n : ℕ}
    {ι κ : Type*} [Fintype κ] {b : ι → C.X (n + 1)} {c : κ → C.X n} {D : Matrix κ ι R}
    (hD : ∀ j, (C.d (n + 1) n).hom (b j) = ∑ k, D k j • c k)
    {b' : ι → (((ModuleCat.restrictScalars g).mapHomologicalComplex _).obj C).X (n + 1)}
    {c' : κ → (((ModuleCat.restrictScalars g).mapHomologicalComplex _).obj C).X n}
    (hb : ∀ j, b' j = b j) (hc : ∀ k, c' k = c k) (j : ι) :
    ((((ModuleCat.restrictScalars g).mapHomologicalComplex _).obj C).d (n + 1) n).hom (b' j) =
      ∑ k, f (D k j) • c' k := by
  refine (congrArg (C.d (n + 1) n).hom (hb j)).trans
    ((hD j).trans (Finset.sum_congr rfl fun k _ => ?_))
  exact congrArg₂ (fun (r : R) (v : C.X n) => r • v) (hg (D k j)).symm (hc k).symm

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] {x y : X}
  {P : Canon.MaximalAbelianCover X x} (K : Canon.CellularChainComplex P) (γ : Path x y)

/-- The official basis of lifted cells at the new base point, in the order of the proofs. -/
def basePointBasis (n : ℕ) : Module.Basis (Fin (K.complex.rank n))
    (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X y)))
    ((CoveringBasePoint.chainComplex P.isQuotientCoveringMap γ).X n) :=
  (CoveringBasePoint.basis (choices K).family P.isQuotientCoveringMap (choices K).sign γ n).reindex
    (K.order n).symm

/-- The chains of this basis are those of the basis at the old base point. -/
theorem basePointBasis_apply (n : ℕ) (j : Fin (K.complex.rank n)) :
    basePointBasis K γ n j = (choices K).basis n j := by
  have h : (choices K).basis n j = (choices K).family.cellularBasis P.isQuotientCoveringMap
    (choices K).sign n (K.order n j) := Module.Basis.reindex_apply _ _ _
  exact (Module.Basis.reindex_apply _ _ _).trans
    ((CoveringBasePoint.basis_apply _ _ _ γ n _).trans h.symm)

/-- The matrices of the proofs at the new base point are those of the official complex. -/
theorem d_basePointBasis (n : ℕ) (j : Fin (K.complex.rank (n + 1))) :
    ((CoveringBasePoint.chainComplex P.isQuotientCoveringMap γ).d (n + 1) n).hom
        (basePointBasis K γ (n + 1) j) =
      ∑ k, (K.changeBasePoint γ).complex.differential n k j • basePointBasis K γ n k := by
  refine restrictScalars_d (f := MonoidAlgebra.mapDomainRingHom ℤ
    (Canon.abelianizedConjEquiv γ).toMonoidHom) (fun r => ?_) (d_basis K n)
    (basePointBasis_apply K γ (n + 1)) (basePointBasis_apply K γ n) j
  exact (MonoidAlgebra.mapDomainRingEquiv ℤ (Canon.abelianizedConjEquiv γ)).symm_apply_apply r

/-- **The change of the base point in the proofs is the official one**, for every cellular chain
complex of the maximal abelian covering in the sense of the proofs and every path. -/
def changeBasePointIso : chainComplex (K.changeBasePoint γ).complex ≅
    CoveringBasePoint.chainComplex P.isQuotientCoveringMap γ :=
  chainComplexIso (B := (K.changeBasePoint γ).complex) (basePointBasis K γ) (d_basePointBasis K γ)

/-- The isomorphism sends the standard basis to the official basis of lifted cells, for the same
lifts, orientations and order of the cells. -/
theorem changeBasePointIso_single (n : ℕ) (j : Fin (K.complex.rank n)) :
    ((changeBasePointIso K γ).hom.f n).hom
        (Pi.single j 1 : (K.changeBasePoint γ).complex.Chains n) =
      CoveringBasePoint.basis (choices K).family P.isQuotientCoveringMap (choices K).sign γ n
        (K.order n j) :=
  (chainComplexIso_single (B := (K.changeBasePoint γ).complex) (basePointBasis K γ)
    (d_basePointBasis K γ) n j).trans (Module.Basis.reindex_apply _ _ _)

end Published2.Links.Torsion
