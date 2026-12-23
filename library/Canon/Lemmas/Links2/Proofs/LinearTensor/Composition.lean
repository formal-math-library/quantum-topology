import Canon.CategoryTheory.Linear.ExternalTensor
import Canon.CategoryTheory.Linear.LinearTensor
import Canon.Other.Proofs.Category.LinearTensor

/-!
# Composition in the tensor product of two linear categories

The tensor product of two linear categories has the pairs of objects as objects and the tensor
products of the spaces of morphisms as spaces of morphisms.  The composition used in the proofs
(`Canon.LinearTensor.compBilin`) is the official one (`CategoryTheory.LinearTensor.compₗ`), and so
the two categories are isomorphic.

## Main results

* `compBilin_eq_compₗ`: over a field the two compositions are the same bilinear map.
* `compBilin_eq_comp`: over any commutative ring the first is the composition of the category of
  pairs beneath the external tensor product `CategoryTheory.Linear.externalTensor`.
* `equivalence`: the two categories of pairs over a field, identified by an equivalence that is the
  identity on pairs and on spaces of morphisms.
-/

open CategoryTheory
open scoped TensorProduct

namespace Published2.Links.LinearTensor

universe w v₁ v₂ u₁ u₂

section Field

variable {k : Type w} [Field k]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- A pair of objects of the tensor product used in the proofs, as an object of the official linear
product of the two categories. -/
def toOfficial (X : Canon.LinearTensor k C D) : CategoryTheory.LinearTensor k C D :=
  ⟨X.fst, X.snd⟩

/-- The composition of the tensor product of two linear categories used in the proofs is the
composition of the official linear product, for all linear categories over a field and all pairs of
objects. -/
theorem compBilin_eq_compₗ (X Y Z : Canon.LinearTensor k C D) :
    Canon.LinearTensor.compBilin X Y Z =
      CategoryTheory.LinearTensor.compₗ (toOfficial X) (toOfficial Y) (toOfficial Z) := by
  refine TensorProduct.ext' fun f f' => TensorProduct.ext' fun g g' => ?_
  simp only [Canon.LinearTensor.compBilin, TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul]
  rfl

/-- The two tensor products of linear categories over a field are the same category: the equivalence
is the identity on pairs of objects and on the tensor products of spaces of morphisms. -/
noncomputable def equivalence :
    Canon.LinearTensor k C D ≌ CategoryTheory.LinearTensor k C D where
  functor :=
    { obj := toOfficial
      map := fun f => f
      map_comp := fun {X Y Z} f g => LinearMap.congr_fun₂ (compBilin_eq_compₗ X Y Z) f g }
  inverse :=
    { obj := fun X => (X.fst, X.snd)
      map := fun f => f
      map_comp := fun {X Y Z} f g => (LinearMap.congr_fun₂
        (compBilin_eq_compₗ (k := k) (X.fst, X.snd) (Y.fst, Y.snd) (Z.fst, Z.snd)) f g).symm }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := Category.id_comp (𝟙 (toOfficial X))

end Field

variable {k : Type w} [CommRing k]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- Over any commutative ring, the composition of the tensor product of two linear categories used
in the proofs is the composition of the category of pairs whose additive closure is the external
tensor product. -/
theorem compBilin_eq_comp (X Y Z : Canon.LinearTensor k C D) :
    Canon.LinearTensor.compBilin X Y Z =
      Linear.TensorPair.comp (R := k) (Linear.TensorPair.mk X.fst X.snd)
        (Linear.TensorPair.mk Y.fst Y.snd) (Linear.TensorPair.mk Z.fst Z.snd) :=
  rfl

end Published2.Links.LinearTensor
