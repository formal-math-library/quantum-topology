import Canon.Lemmas.Links2.CircleCovering
import Canon.Lemmas.Links2.Proofs.Torsion.CellularComplex
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CircleComplex

/-!
# The cellular chain complex of the circle

The theorems on torsions compute with a based complex of matrices, the cellular chain complex of the
line over the circle.  It is the official complex with its basis.

## Main results

* `Published2.Links.Torsion.circleBasedIso`, `Published2.Links.Torsion.circleBasedIso_single`: the
  based complex of matrices is the official complex with its basis.
* `Published2.Links.Torsion.circleComplexIso`, `Published2.Links.Torsion.circleComplexIso_basis`: so
  is the cellular chain complex of the line, with the lifts that the theorems choose.
-/

open CategoryTheory Topology.CWComplex Canon.TorsionExample

noncomputable section

namespace Published2.Links.Torsion

/-- The matrices of the based complex are those of the official complex of the circle. -/
theorem d_circleCovering_basis (i : ℕ) (j : Fin (circleBased.rank (i + 1))) :
    ((CircleCovering.chainComplex generator).d (i + 1) i).hom
        (CircleCovering.basis generator (i + 1) j) =
      ∑ k, circleBased.differential i k j • CircleCovering.basis generator i k :=
  match i, j with
  | 0, (j : Fin 1) => by
    obtain rfl := Subsingleton.elim j 0
    exact (CircleCovering.d_basis generator).trans (Fin.sum_univ_one fun k : Fin 1 =>
      circleBased.differential 0 k (0 : Fin 1) • CircleCovering.basis generator 0 k).symm
  | _ + 1, j => j.elim0

/-- **The based complex of the circle** is the official complex, for the generator of the first
homology group. -/
def circleBasedIso : chainComplex circleBased ≅ CircleCovering.chainComplex generator :=
  chainComplexIso (CircleCovering.basis generator) d_circleCovering_basis

/-- The standard basis of the based complex is the official basis. -/
theorem circleBasedIso_single (i : ℕ) (j : Fin (circleBased.rank i)) :
    (circleBasedIso.hom.f i).hom (Pi.single j 1 : circleBased.Chains i) =
      CircleCovering.basis generator i j :=
  chainComplexIso_single _ d_circleCovering_basis i j

attribute [local instance] cwComplex finite_cwComplex

/-- **The cellular chain complex of the line over the circle** is the official complex. -/
def circleComplexIso : coveringCellularChainComplex cover.isQuotientCoveringMap ≅
    CircleCovering.chainComplex generator :=
  (complexIso circleComplex).symm ≪≫ circleBasedIso

/-- The official basis of the lifted cells of the line corresponds to the official basis of the
complex of the circle. -/
theorem circleComplexIso_basis (i : ℕ) (j : Fin (circleBased.rank i)) :
    (circleComplexIso.hom.f i).hom ((choices circleComplex).family.cellularBasis
      cover.isQuotientCoveringMap (choices circleComplex).sign i (cellOrder i j)) =
        CircleCovering.basis generator i j := by
  refine (congrArg _ (complexIso_single circleComplex i j).symm).trans ?_
  exact (congrArg (fun f : chainComplex circleBased ⟶ chainComplex circleBased =>
    (circleBasedIso.hom.f i).hom ((f.f i).hom (Pi.single j 1 : circleBased.Chains i)))
      (complexIso circleComplex).hom_inv_id).trans (circleBasedIso_single i j)

end Published2.Links.Torsion
