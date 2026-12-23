import Canon.AlgebraicTopology.InstantonFloer.PGroup
import Canon.BarNatan.Projectivization
import Canon.Other.Proofs.Category.UpToSign

/-!
# Equality of morphisms up to sign

`Canon.signRel C` relates two morphisms of a preadditive category `C` that are equal or negatives
of one another.  It is the relation `BarNatan.signRel C`, and for the category of abelian groups
it is the relation `InstantonFloer.signRel`.

## Main statements

* `Published.Links.SignRelation.signRel`: for abelian groups, `Canon.signRel` is
  `InstantonFloer.signRel`.
* `Published.Links.SignRelation.signRel_eq_barNatan`: for every preadditive category,
  `Canon.signRel` is `BarNatan.signRel`.
-/

open CategoryTheory

namespace Published.Links.SignRelation

/-- **Equality up to sign of homomorphisms of abelian groups.**  On the category of abelian groups
the relation `Canon.signRel` of a preadditive category is the relation `InstantonFloer.signRel`:
both relate `f` to `g` when `g = f` or `g = -f`. -/
theorem signRel : Canon.signRel AddCommGrpCat.{0} = InstantonFloer.signRel := by
  funext A B f g
  exact propext ⟨fun h => h.imp Eq.symm fun e => by rw [e, neg_neg],
    fun h => h.imp Eq.symm fun e => by rw [e, neg_neg]⟩

/-- **Equality up to sign of the morphisms of a preadditive category.**  The relations
`Canon.signRel` and `BarNatan.signRel` of any preadditive category are the same. -/
theorem signRel_eq_barNatan (C : Type*) [Category* C] [Preadditive C] :
    Canon.signRel C = BarNatan.signRel C := rfl

end Published.Links.SignRelation
