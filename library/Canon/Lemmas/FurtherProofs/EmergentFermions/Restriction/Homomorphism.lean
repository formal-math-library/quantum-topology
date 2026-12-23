/-
Monoidal homomorphisms to the marked objects of a restriction.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Monoidal

/-!
# Monoidal homomorphisms to marked objects

A monoidal homomorphism to a monoidal bicategory `C` whose values carry marks of a restriction of
`C` is one to the marked objects when its structure 1-morphisms belong to the class. All cells and
all laws are those of `C`.

* `FurtherProofs.EmergentFermions.Restriction.MonoidalLifts`: the marks of the values.
* `FurtherProofs.EmergentFermions.Restriction.MonoidalLifts.homomorphism`
-/

universe x w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.Restriction

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {R : Restriction.{x} MC}
  {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}

/-- Marks on the values of a monoidal homomorphism for which its structure 1-morphisms belong to the
class. -/
structure MonoidalLifts (K : MonoidalHomomorphism MZ MC) (m : ∀ z, R.Mark (K.obj z)) : Prop where
  map {y z : Z} (f : y ⟶ z) : R.Mem (m y) (m z) (K.map f)
  χ (y z : Z) : R.Mem (R.tensorMark (m y) (m z)) (m (MZ.tensorObj y z)) (K.χ.hom.app (y, z))
  χInv (y z : Z) : R.Mem (m (MZ.tensorObj y z)) (R.tensorMark (m y) (m z)) (K.χ.inv.app (y, z))
  ι : R.Mem R.unitMark (m MZ.tensorUnit.unit) K.ι.hom
  ιInv : R.Mem (m MZ.tensorUnit.unit) R.unitMark K.ι.inv

variable {K : MonoidalHomomorphism MZ MC} {m : ∀ z, R.Mark (K.obj z)} (hK : R.MonoidalLifts K m)

namespace MonoidalLifts

/-- The pseudofunctor to marked objects. -/
def pseudofunctor : Z ⥤ᵖ R.Obj where
  obj z := ⟨K.obj z, m z⟩
  map f := ⟨K.map f, hK.map f⟩
  map₂ η := ⟨K.map₂ η⟩
  map₂_id f := Cell.ext (K.map₂_id f)
  map₂_comp η θ := Cell.ext (K.map₂_comp η θ)
  mapId z := iso (K.mapId z)
  mapComp f g := iso (K.mapComp f g)
  map₂_whisker_left f _ _ η := Cell.ext (K.map₂_whisker_left f η)
  map₂_whisker_right η h := Cell.ext (K.map₂_whisker_right η h)
  map₂_associator f g h := Cell.ext (K.map₂_associator f g h)
  map₂_left_unitor f := Cell.ext (K.map₂_left_unitor f)
  map₂_right_unitor f := Cell.ext (K.map₂_right_unitor f)

/-- The tensor comparison at marked objects. -/
def tensorHom : (hK.pseudofunctor.prod hK.pseudofunctor).comp R.tensor ⟶
    MZ.tensor.comp hK.pseudofunctor where
  app X := ⟨K.χ.hom.app X, hK.χ X.1 X.2⟩
  naturality f := iso (K.χ.hom.naturality f)
  naturality_naturality η := Cell.ext (K.χ.hom.naturality_naturality η)
  naturality_id X := Cell.ext (K.χ.hom.naturality_id X)
  naturality_comp f g := Cell.ext (K.χ.hom.naturality_comp f g)

/-- The inverse tensor comparison at marked objects. -/
def tensorInv : MZ.tensor.comp hK.pseudofunctor ⟶
    (hK.pseudofunctor.prod hK.pseudofunctor).comp R.tensor where
  app X := ⟨K.χ.inv.app X, hK.χInv X.1 X.2⟩
  naturality f := iso (K.χ.inv.naturality f)
  naturality_naturality η := Cell.ext (K.χ.inv.naturality_naturality η)
  naturality_id X := Cell.ext (K.χ.inv.naturality_id X)
  naturality_comp f g := Cell.ext (K.χ.inv.naturality_comp f g)

/-- The tensor comparison at marked objects, as an adjoint equivalence. -/
def tensorComparison : Bicategory.Equivalence
    ((hK.pseudofunctor.prod hK.pseudofunctor).comp R.tensor) (MZ.tensor.comp hK.pseudofunctor) where
  hom := hK.tensorHom
  inv := hK.tensorInv
  unit := Pseudofunctor.StrongTrans.isoMk (fun X => iso ((appEquivalence K.χ X).unit))
    (fun f => Cell.ext (K.χ.unit.hom.as.naturality f))
  counit := Pseudofunctor.StrongTrans.isoMk (fun X => iso ((appEquivalence K.χ X).counit))
    (fun f => Cell.ext (K.χ.counit.hom.as.naturality f))
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X =>
    Cell.ext (Equivalence.appAdjunction K.χ X).left_triangle)

/-- **The monoidal homomorphism to marked objects.** -/
def homomorphism : MonoidalHomomorphism MZ R.monoidal where
  toPseudofunctor := hK.pseudofunctor
  χ := hK.tensorComparison
  ι := R.equivalence (X := R.unitObj) (Y := hK.pseudofunctor.obj MZ.tensorUnit.unit) K.ι hK.ι
    hK.ιInv
  ω X Y W := iso (K.ω X Y W)
  ω_naturality f g h := Cell.ext (K.ω_naturality f g h)
  γ X := iso (K.γ X)
  γ_naturality f := Cell.ext (K.γ_naturality f)
  δ X := iso (K.δ X)
  δ_naturality f := Cell.ext (K.δ_naturality f)
  hta1 X Y W V := Cell.ext (K.hta1 X Y W V)
  hta2 X Y := Cell.ext (K.hta2 X Y)

end MonoidalLifts

end FurtherProofs.EmergentFermions.Restriction

end
