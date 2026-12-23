import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Associahedron
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.ComparisonCochain

/-!
# Data of fusion 2-categories with a fermion

A finite group with a central involution, the cochains of an associator and the scalars of a
pentagonator make a fermion delooping a monoidal bicategory. Cochains compare two of them.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDatum`: the data.
* `FurtherProofs.EmergentFermions.FermionDatum.Comparison`: the comparisons.
-/

namespace FurtherProofs.EmergentFermions

/-- The data of a fusion 2-category with a fermion: a finite group with a central involution, an
associator and the scalars of a pentagonator. -/
structure FermionDatum where
  /-- The group. -/
  group : Type
  [isGroup : Group group]
  [isFinite : Finite group]
  /-- The involution. -/
  involution : CentralInvolution group
  ne_one : involution.elt ≠ 1
  /-- The associator. -/
  cochain : AssociatorCochain involution
  isCocycle : cochain.IsCocycle
  /-- The scalars of the pentagonator. -/
  scalar : group → group → group → group → ℂˣ
  isPentagonScalar : FermionDelooping.IsPentagonScalar cochain scalar
  isAssociahedronScalar : FermionDelooping.IsAssociahedronScalar cochain scalar

namespace FermionDatum

instance (d : FermionDatum) : Group d.group := d.isGroup

instance (d : FermionDatum) : Finite d.group := d.isFinite

/-- Cochains that compare two data along an isomorphism of the groups. -/
structure Comparison (d d' : FermionDatum) where
  /-- The isomorphism of the groups. -/
  equiv : d.group ≃* d'.group
  map_involution : equiv d.involution.elt = d'.involution.elt
  /-- The automorphism of the tensor product. -/
  cochain : ComparisonCochain d.involution
  compares : cochain.Compares d.cochain (d'.cochain.pullback equiv.toMonoidHom map_involution)
  /-- The scalars of the associativity cells. -/
  scalar : d.group → d.group → d.group → ℂˣ
  isAssocScalar : FermionDelooping.IsAssocScalar d.cochain
    (d'.cochain.pullback equiv.toMonoidHom map_involution) cochain scalar
  isHomomorphismScalar : FermionDelooping.IsHomomorphismScalar d.cochain
    (d'.cochain.pullback equiv.toMonoidHom map_involution) cochain d.scalar
      (fun k l m p => d'.scalar (equiv k) (equiv l) (equiv m) (equiv p)) scalar

end FermionDatum

end FurtherProofs.EmergentFermions
