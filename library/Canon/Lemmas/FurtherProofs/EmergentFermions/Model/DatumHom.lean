import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.ComparisonHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Presentation

/-!
# Homomorphisms of data

Cochains may make a homomorphism of groups monoidal for the deloopings of two data. The comparisons
of data are examples.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDatum.Hom`: the cochains.
-/

universe v u

open CategoryTheory MonoidalCategory Limits
open scoped Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions.FermionDatum

open FermionDelooping

/-- Cochains that make a homomorphism of groups monoidal. -/
structure Hom (d d' : FermionDatum) where
  /-- The homomorphism of the groups. -/
  map : d.group →* d'.group
  map_involution : map d.involution.elt = d'.involution.elt
  /-- The comparison of the tensor products. -/
  cochain : ComparisonCochain d.involution
  compares : cochain.Compares d.cochain (d'.cochain.pullback map map_involution)
  /-- The scalars of the associativity cells. -/
  scalar : d.group → d.group → d.group → ℂˣ
  isAssocScalar : IsAssocScalar d.cochain (d'.cochain.pullback map map_involution) cochain scalar
  isHomomorphismScalar : IsHomomorphismScalar d.cochain (d'.cochain.pullback map map_involution)
    cochain d.scalar (fun k l m p => d'.scalar (map k) (map l) (map m) (map p)) scalar

variable {d d' : FermionDatum}

/-- A comparison as a homomorphism. -/
def Comparison.toHom (E : d.Comparison d') : d.Hom d' where
  map := E.equiv
  map_involution := E.map_involution
  cochain := E.cochain
  compares := E.compares
  scalar := E.scalar
  isAssocScalar := E.isAssocScalar
  isHomomorphismScalar := E.isHomomorphismScalar

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}

/-- The functor of a homomorphism satisfies the axiom (HTA1). -/
theorem Hom.hta1 (P : LineCrossing F) (E : d.Hom d') : Bicategory.TensorComparison.HTA1
    (comparison P E.map E.map_involution E.cochain).hom (assocCell P E.compares E.scalar)
    (d.pentagonator P) (d'.pentagonator P) := by
  by_cases h₀ : IsZero (𝟙_ M)
  · exact fun A B C D => IsZero.eq_of_src (C := M)
      ((isZero_tensor_left h₀ _).of_iso (λ_ _).symm) _ _
  · exact (hta1_iff P h₀ (value_pentagonator P d.cochain d.isPentagonScalar d.isCocycle)
      (value_pentagonator P d'.cochain d'.isPentagonScalar d'.isCocycle) E.compares E.scalar).2
        E.isHomomorphismScalar

end FurtherProofs.EmergentFermions.FermionDatum
