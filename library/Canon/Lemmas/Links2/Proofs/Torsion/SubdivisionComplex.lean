/-
The cellular chain complex of a subdivision, in a proof's version and officially.
-/
import Canon.Lemmas.Links2.Proofs.Torsion.CellularComplex
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Subdivision.ChainMap

/-!
# The cellular chain complex of a subdivision

A proof writes `Canon.CellularSubdivision.newComplex` for the based cellular chain complex of the
maximal abelian covering of a subdivided CW complex. For every subdivision it is the official
complex `Topology.CWComplex.coveringCellularChainComplex` of the finer CW structure, with the
official basis `Topology.CWComplex.FundamentalFamily.cellularBasis` of its lifted cells.

## Main results

* `newComplexIso`: the isomorphism of the complexes.
* `newComplexIso_single`: it takes the standard basis to the official one.
-/

open CategoryTheory Set Topology Topology.CWComplex

noncomputable section

namespace Published2.Links.Torsion

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] {x : X}
  (X' : Canon.CellularSubdivision X) {P : Canon.MaximalAbelianCover X x}
  (K' : Canon.CellularChainComplex (X'.cover P))

/-- **The proof's complex of a subdivision is the official cellular chain complex** of the maximal
abelian covering, for the finer CW structure. -/
def newComplexIso :
    (chainComplex (X'.newComplex K') : ChainComplex (ModuleCat (MonoidAlgebra ℤ
      (Abelianization (FundamentalGroup X'.Space (X'.point x))))) ℕ) ≅
      coveringCellularChainComplex (X'.cover P).isQuotientCoveringMap :=
  complexIso K'

/-- The isomorphism sends the standard basis to the official basis of the lifted new cells. -/
theorem newComplexIso_single (n : ℕ) (j : Fin ((X'.newComplex K').rank n)) :
    ((newComplexIso X' K').hom.f n).hom (Pi.single j 1 : (X'.newComplex K').Chains n) =
      (choices K').family.cellularBasis (X'.cover P).isQuotientCoveringMap (choices K').sign n
        (K'.order n j) :=
  complexIso_single K' n j

end Published2.Links.Torsion
