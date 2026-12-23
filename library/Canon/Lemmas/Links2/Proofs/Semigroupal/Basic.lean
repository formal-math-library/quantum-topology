import Canon.Lemmas.TensorCat.GradedExtension.GlueUnitor
import Canon.Published2.Semigroupal.Monoidal

/-!
# Associative tensor products and semigroup categories

An associative tensor product with the pentagon, `TensorCat.Semigroupal`, is the structure of a
semigroup category.  For an idempotent object that can be cancelled the unitors and the monoidal
category are the official ones.

## Main results

* `Published2.Links.Semigroupal.semigroupalEquiv`
* `Published2.Links.Semigroupal.leftUnitorIso_eq`, `Published2.Links.Semigroupal.rightUnitorIso_eq`
* `Published2.Links.Semigroupal.monoidalCategory_eq`
-/

universe v u

open CategoryTheory
open CategoryTheory.SemigroupCategory (tensor)
open scoped CategoryTheory.Prod

namespace Published2.Links.Semigroupal

variable {D : Type u} [Category.{v} D]

/-- The associative tensor products with the pentagon on a category, `TensorCat.Semigroupal`, are
the structures of a semigroup category on it, `Published2.Semigroupal.SemigroupCategory`. -/
def semigroupalEquiv :
    TensorCat.Semigroupal D ≃ Published2.Semigroupal.SemigroupCategory D where
  toFun S :=
    { tensor :=
        { obj p := S.tensorObj p.1 p.2
          map f := S.tensorHom f.1 f.2
          map_id p := S.tensorHom_id p.1 p.2
          map_comp f g := S.tensorHom_comp f.1 g.1 f.2 g.2 }
      associator := S.assoc
      associator_naturality := S.assoc_naturality
      pentagon := S.pentagon }
  invFun S :=
    { tensorObj X Y := S.tensor.obj (X, Y)
      tensorHom f g := S.tensor.map (f ×ₘ g)
      tensorHom_id X Y := S.tensor.map_id (X, Y)
      tensorHom_comp f f' g g' := S.tensor.map_comp (f ×ₘ g) (f' ×ₘ g')
      assoc := S.associator
      assoc_naturality := S.associator_naturality
      pentagon := S.pentagon }
  left_inv _ := rfl
  right_inv _ := rfl

variable (S : TensorCat.Semigroupal D) {e : D} (u : S.tensorObj e e ≅ e)

/-- The left unitor of an idempotent object, `TensorCat.Semigroupal.leftUnitorIso`, is the left unit
constraint of the semigroup category, `Published2.Semigroupal.leftUnitConstraint`. -/
theorem leftUnitorIso_eq [hf : (S.leftMul e).Full] [hi : (S.leftMul e).Faithful] (X : D) :
    letI := semigroupalEquiv S
    haveI : (Prod.sectR e D ⋙ tensor).Full := hf
    haveI : (Prod.sectR e D ⋙ tensor).Faithful := hi
    S.leftUnitorIso u X = (Published2.Semigroupal.leftUnitConstraint e u).app X :=
  rfl

/-- The right unitor of an idempotent object, `TensorCat.Semigroupal.rightUnitorIso`, is the right
unit constraint of the semigroup category, `Published2.Semigroupal.rightUnitConstraint`. -/
theorem rightUnitorIso_eq [hf : (S.rightMul e).Full] [hi : (S.rightMul e).Faithful] (X : D) :
    letI := semigroupalEquiv S
    haveI : (Prod.sectL D e ⋙ tensor).Full := hf
    haveI : (Prod.sectL D e ⋙ tensor).Faithful := hi
    S.rightUnitorIso u X = (Published2.Semigroupal.rightUnitConstraint e u).app X :=
  rfl

/-- The monoidal category with a given idempotent object as its unit,
`TensorCat.Semigroupal.monoidalCategory`, is `Published2.Semigroupal.monoidalCategory`. -/
theorem monoidalCategory_eq [hf : (S.leftMul e).Full] [hi : (S.leftMul e).Faithful]
    [hf' : (S.rightMul e).Full] [hi' : (S.rightMul e).Faithful] :
    letI := semigroupalEquiv S
    haveI : (Prod.sectR e D ⋙ tensor).Full := hf
    haveI : (Prod.sectR e D ⋙ tensor).Faithful := hi
    haveI : (Prod.sectL D e ⋙ tensor).Full := hf'
    haveI : (Prod.sectL D e ⋙ tensor).Faithful := hi'
    S.monoidalCategory u = Published2.Semigroupal.monoidalCategory e u :=
  rfl

end Published2.Links.Semigroupal
