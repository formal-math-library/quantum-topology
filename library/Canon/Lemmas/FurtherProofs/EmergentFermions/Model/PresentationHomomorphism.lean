import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.ComparisonSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.DatumHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.TwoUnitors
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.HomomorphismUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.Coherence

/-!
# Presentations and homomorphisms of data as monoidal homomorphisms

The delooping of a datum is a monoidal bicategory. Its presentations and the homomorphisms of data
are monoidal homomorphisms.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDatum.monoidal`: the monoidal bicategory of a datum.
* `FurtherProofs.EmergentFermions.FermionDatum.Presentation.homomorphism`
* `FurtherProofs.EmergentFermions.FermionDatum.Hom.homomorphism`
* `FurtherProofs.EmergentFermions.FermionDatum.Comparison.homomorphism`
-/

universe w v₀ v u₀ u

open CategoryTheory Bicategory MonoidalCategory

noncomputable section

namespace FurtherProofs.EmergentFermions.FermionDatum

variable {M : Type u₀} [Category.{v₀} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {P : LineCrossing F} {d d' : FermionDatum}

variable (P d) in
/-- The monoidal bicategory of a datum. -/
def monoidal : MonoidalBicategory (FermionDelooping F d.involution) :=
  monoidalOfUnit (d.associahedron P) (FermionDelooping.tensorUnit P d.cochain)

/-- A presentation as a monoidal homomorphism. -/
def Presentation.homomorphism {D : Type u} [Bicategory.{w, v} D] [∀ a b : D, Preadditive (a ⟶ b)]
    [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D} (p : d.Presentation P MD) :
    MonoidalHomomorphism (d.monoidal P) MD :=
  homomorphismOfTensor (MB := d.monoidal P) p.χ p.unit p.ω p.ω_naturality p.hta1

variable (P) in
/-- A homomorphism of data as a monoidal homomorphism. -/
def Hom.homomorphism (E : d.Hom d') : MonoidalHomomorphism (d.monoidal P) (d'.monoidal P) :=
  have e : (⟨1⟩ : FermionDelooping F d'.involution) = ⟨E.map 1⟩ := congrArg _ (map_one E.map).symm
  let ι : Bicategory.Equivalence (⟨1⟩ : FermionDelooping F d'.involution) ⟨E.map 1⟩ := e ▸ .id _
  homomorphismOfTensor (MB := d.monoidal P) (MB' := d'.monoidal P)
    (FermionDelooping.comparison P E.map E.map_involution E.cochain)
    ι (FermionDelooping.assocCell P E.compares E.scalar)
    (FermionDelooping.assocCell_natural P E.compares E.isAssocScalar) (E.hta1 P)

variable (P) in
/-- A comparison of data as a monoidal homomorphism. -/
def Comparison.homomorphism (E : d.Comparison d') :
    MonoidalHomomorphism (d.monoidal P) (d'.monoidal P) :=
  E.toHom.homomorphism P

end FurtherProofs.EmergentFermions.FermionDatum

end
