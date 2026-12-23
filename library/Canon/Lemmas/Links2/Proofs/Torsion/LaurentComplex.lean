/-
The cellular chain complex of the maximal abelian covering over Laurent polynomials.
-/
import Canon.Lemmas.Links2.Proofs.Torsion.CellularComplex
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LaurentCoverOrders
import Canon.Published2.AbelianCovering.LaurentChains

/-!
# The cellular chain complex over Laurent polynomials

When the first homology group of a CW complex is a lattice, the cellular chain complex of the
maximal abelian covering is a complex over a ring of Laurent polynomials. The version of the proofs,
`Canon.CellularChainComplex.laurentComplex`, consists of matrices. They are the matrices of the
official complex in the official basis of lifted cells.

## Main results

* `Published2.Links.Torsion.laurentIso`, `Published2.Links.Torsion.laurentIso_single`
-/

open Topology Topology.CWComplex
open Published2.AbelianCovering (laurentEquiv laurentBasis)

noncomputable section

namespace Published2.Links.Torsion

section Lattice

variable {H : Type} [CommGroup H] {n : ℕ} (a : H ≃* Multiplicative (Fin n → ℤ))

/-- The basis of a lattice in which its coordinates are given. -/
def latticeBasis : Module.Basis (Fin n) ℤ (Additive H) :=
  .ofEquivFun (MulEquiv.toAdditiveLeft a).toIntLinearEquiv

/-- Laurent polynomials whose exponents are families or finitely supported families of integers. -/
def exponentEquiv (n : ℕ) : AddMonoidAlgebra ℤ (Fin n → ℤ) ≃+* AddMonoidAlgebra ℤ (Fin n →₀ ℤ) :=
  AddMonoidAlgebra.mapDomainRingEquiv ℤ (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).symm.toAddEquiv

/-- The two identifications of the group ring of a lattice with Laurent polynomials agree. -/
theorem laurentEquiv_exponentEquiv (r : MonoidAlgebra ℤ H) :
    laurentEquiv (latticeBasis a) (exponentEquiv n (Canon.groupRingEquivMultiLaurent a r)) = r := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]; rfl
  | add r s hr hs => simp only [map_add, hr, hs]; rfl
  | single h m =>
    have e : MonoidAlgebra.single h m = m • MonoidAlgebra.of ℤ H h := by simp
    rw [e, map_zsmul, map_zsmul, map_zsmul, Canon.groupRingEquivMultiLaurent_of]
    have h1 : (latticeBasis a).repr.symm ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).symm
        (a h).toAdd) = Additive.ofMul h := (LinearEquiv.symm_apply_eq _).2 rfl
    refine congrArg (m • ·) ?_
    rw [exponentEquiv, AddMonoidAlgebra.mapDomainRingEquiv_single,
      AbelianCovering.laurentEquiv_single]
    exact congrArg (fun g => MonoidAlgebra.single (Multiplicative.ofAdd g) (1 : ℤ)) h1

end Lattice

section Complex

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)] {x : X}
  {P : Canon.MaximalAbelianCover X x} (K : Canon.CellularChainComplex P) {n : ℕ}
  (a : Abelianization (FundamentalGroup X x) ≃* Multiplicative (Fin n → ℤ))

variable (P) in
/-- The official cellular chain complex of the covering over Laurent polynomials. -/
abbrev officialLaurent :
    ChainComplex (ModuleCat (AddMonoidAlgebra ℤ (Fin n →₀ ℤ))) ℕ :=
  AbelianCovering.laurentComplex P.isQuotientCoveringMap.toAdditive (latticeBasis a)

/-- The official basis of lifted cells, in the order of the proofs. -/
def officialBasis (i : ℕ) : Module.Basis (Fin (K.complex.rank i))
    (AddMonoidAlgebra ℤ (Fin n →₀ ℤ)) ((officialLaurent P a).X i) :=
  (laurentBasis (choices K).family P.isQuotientCoveringMap.toAdditive (latticeBasis a)
    (choices K).sign i).reindex (K.order i).symm

/-- Its members are the classes of the lifted cells. -/
theorem officialBasis_apply (i : ℕ) (j : Fin (K.complex.rank i)) :
    officialBasis K a i j =
      laurentBasis (choices K).family P.isQuotientCoveringMap.toAdditive (latticeBasis a)
        (choices K).sign i (K.order i j) :=
  Module.Basis.reindex_apply _ _ _

variable (P) in
/-- The chains over Laurent polynomials are those over the group ring. -/
def overGroupRing (i : ℕ) : (officialLaurent P a).X i ≃+
    (coveringCellularChainComplex P.isQuotientCoveringMap).X i :=
  AddEquiv.refl _

/-- A Laurent polynomial acts as the element of the group ring that it stands for. -/
theorem overGroupRing_smul (i : ℕ) (r : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)))
    (y : (officialLaurent P a).X i) :
    overGroupRing P a i (exponentEquiv n (Canon.groupRingEquivMultiLaurent a r) • y) =
      r • overGroupRing P a i y :=
  congrArg (fun c : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) =>
    c • overGroupRing P a i y) (laurentEquiv_exponentEquiv a r)

/-- The boundary of a chain does not depend on the ring. -/
theorem overGroupRing_d (i : ℕ) (y : (officialLaurent P a).X (i + 1)) :
    overGroupRing P a i (((officialLaurent P a).d (i + 1) i).hom y) =
      ((coveringCellularChainComplex P.isQuotientCoveringMap).d (i + 1) i).hom
        (overGroupRing P a (i + 1) y) :=
  rfl

/-- The members of the official basis are those of the basis over the group ring. -/
theorem overGroupRing_officialBasis (i : ℕ) (j : Fin (K.complex.rank i)) :
    overGroupRing P a i (officialBasis K a i j) = (choices K).basis i j := by
  have h1 := AbelianCovering.restrictBasis_apply (laurentEquiv (latticeBasis a))
    ((choices K).family.cellularBasis
      P.isQuotientCoveringMap.toAdditive.toMultiplicative (choices K).sign i) (K.order i j)
  have h2 := Module.Basis.reindex_apply ((choices K).family.cellularBasis
    P.isQuotientCoveringMap (choices K).sign i) ((choices K).order i).symm j
  exact (congrArg (overGroupRing P a i) (officialBasis_apply K a i j)).trans
    ((congrArg (overGroupRing P a i) h1).trans h2.symm)

/-- The boundary maps have the same matrices. -/
theorem d_officialBasis (i : ℕ) (j : Fin (K.complex.rank (i + 1))) :
    ((officialLaurent P a).d (i + 1) i).hom (officialBasis K a (i + 1) j) =
      ∑ k, ((K.laurentComplex a).baseChange (exponentEquiv n).toRingHom).differential i k j •
        officialBasis K a i k := by
  refine (overGroupRing P a i).injective ?_
  rw [overGroupRing_d, overGroupRing_officialBasis, d_basis, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← overGroupRing_officialBasis K a]
  exact (overGroupRing_smul a i _ _).symm

/-- **The complexes agree.** Over Laurent polynomials, the complex of the proofs is the official
cellular chain complex of the maximal abelian covering. -/
def laurentIso :
    chainComplex ((K.laurentComplex a).baseChange (exponentEquiv n).toRingHom) ≅
      AbelianCovering.laurentComplex P.isQuotientCoveringMap.toAdditive (latticeBasis a) :=
  chainComplexIso (officialBasis K a) (d_officialBasis K a)

/-- The isomorphism sends the standard basis to the official basis of the lifted cells. -/
theorem laurentIso_single (i : ℕ) (j : Fin (K.complex.rank i)) :
    ((laurentIso K a).hom.f i).hom
        (Pi.single j 1 : ((K.laurentComplex a).baseChange (exponentEquiv n).toRingHom).Chains i) =
      laurentBasis (choices K).family P.isQuotientCoveringMap.toAdditive (latticeBasis a)
        (choices K).sign i (K.order i j) :=
  (chainComplexIso_single (B := (K.laurentComplex a).baseChange (exponentEquiv n).toRingHom)
    (officialBasis K a) (d_officialBasis K a) i j).trans (officialBasis_apply K a i j)

end Complex

end Published2.Links.Torsion
