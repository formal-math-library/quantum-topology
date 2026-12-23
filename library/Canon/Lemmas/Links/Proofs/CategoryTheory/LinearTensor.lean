import Canon.CategoryTheory.Linear.LinearTensor
import Canon.Other.Proofs.Category.LinearTensor.Linear

/-!
# The tensor product of two linear categories

The tensor product of two linear categories is defined twice in the library, as
`CategoryTheory.LinearTensor` and as `Canon.LinearTensor`. The objects of either are the pairs of
objects, the morphisms of two pairs are the tensor product of the two spaces of morphisms, and
composition is that of the two factors. The first is defined over a field, the second over any
commutative ring. Over a field the two are isomorphic linear categories.

## Main definitions

* `Published.Links.LinearTensor.equivalence`: the isomorphism, as an equivalence.

## Main results

* `Published.Links.LinearTensor.linearTensor`: the equivalence is linear and bijective on objects
  and on morphisms, and it keeps the components of a pair and the pure tensors of morphisms.
-/

universe w v v' u u'

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace Published.Links.LinearTensor

variable {k : Type w} [Field k] {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K]
  {L : Type u'} [Category.{v'} L] [Preadditive L] [Linear k L]

/-- The two compositions, `CategoryTheory.LinearTensor.compₗ` and
`Canon.LinearTensor.compBilin`, are the same bilinear map. -/
theorem compₗ_eq (X Y Z : CategoryTheory.LinearTensor k K L) :
    CategoryTheory.LinearTensor.compₗ X Y Z =
      Canon.LinearTensor.compBilin (k := k) (X.fst, X.snd) (Y.fst, Y.snd) (Z.fst, Z.snd) := by
  refine TensorProduct.ext' fun a b => TensorProduct.ext' fun c d => ?_
  simp [CategoryTheory.LinearTensor.compₗ, Canon.LinearTensor.compBilin]

variable (k K L)

/-- The equivalence from `CategoryTheory.LinearTensor` to `Canon.LinearTensor`: it keeps the pairs
of objects and the tensors of morphisms. -/
def equivalence : CategoryTheory.LinearTensor k K L ≌ Canon.LinearTensor k K L where
  functor :=
    { obj X := (X.fst, X.snd)
      map f := f
      map_id _ := rfl
      map_comp f g := congr($(compₗ_eq _ _ _) f g) }
  inverse :=
    { obj X := ⟨X.fst, X.snd⟩
      map f := f
      map_id _ := rfl
      map_comp f g := congr($(compₗ_eq ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩) f g).symm }
  unitIso := NatIso.ofComponents (fun X => Iso.refl X) fun f =>
    (Category.comp_id f).trans (Category.id_comp f).symm
  counitIso := NatIso.ofComponents (fun X => Iso.refl X) fun f =>
    (Category.comp_id f).trans (Category.id_comp f).symm
  functor_unitIso_comp _ := Category.comp_id _

/-- **The two tensor products of linear categories agree.** The equivalence from
`CategoryTheory.LinearTensor` to `Canon.LinearTensor` is linear, it is bijective on objects, where
it keeps the two components, and on the morphisms between two objects, and it takes the tensor of
a morphism of the first category with a morphism of the second to the same tensor. -/
theorem linearTensor :
    (equivalence k K L).functor.Additive ∧ (equivalence k K L).functor.Linear k ∧
      Function.Bijective (equivalence k K L).functor.obj ∧
      (∀ (X : K) (Y : L), (equivalence k K L).functor.obj ⟨X, Y⟩ = Canon.LinearTensor.mk X Y) ∧
      (∀ X Y : CategoryTheory.LinearTensor k K L,
        Function.Bijective ((equivalence k K L).functor.map : (X ⟶ Y) → _)) ∧
      ∀ (X Y : CategoryTheory.LinearTensor k K L) (f : X.fst ⟶ Y.fst) (g : X.snd ⟶ Y.snd),
        (equivalence k K L).functor.map (show X ⟶ Y from f ⊗ₜ[k] g) =
          Canon.LinearTensor.homMk f g :=
  ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, ⟨fun _ _ h => congr(⟨($h).1, ($h).2⟩), fun X => ⟨⟨X.1, X.2⟩, rfl⟩⟩,
    fun _ _ => rfl, fun _ _ => Function.bijective_id, fun _ _ _ _ => rfl⟩

end Published.Links.LinearTensor
