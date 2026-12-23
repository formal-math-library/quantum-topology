import Canon.Lemmas.FurtherTheory.FusionTwo.SuspensionUnique
import Canon.TensorCat.Suspension.CompositeHomomorphism

/-!
# The product of a structure that extends the delooping

Let `B` be a braided fusion category. The product of every monoidal structure on the module
categories of `B` that extends the delooping is, as a homomorphism of two variables, the one given
by universal balanced functors. Conversely a monoidal structure with this product extends the
delooping.

## Main results

* `FurtherTheory.nonempty_equivalence_tensor`: the product of an extension of the delooping.
* `FurtherTheory.nonempty_deloopingExtension`: a structure with the product extends the delooping.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory HigherFusion
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherTheory

attribute [local instance] TensorCat.mopPreadditive TensorCat.mopLinear
  TensorCat.mopMonoidalPreadditive TensorCat.mopMonoidalLinear TensorCat.mopIsMultifusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {B : Type (max u v)} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B]
  [MonoidalLinear k B] [TensorCat.IsFusion k B]
  {M : MonoidalBicategory (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ)}
  (P : TensorCat.Suspension.Products.{w, v, max u v} k Bᴹᵒᵖ)

/-- The product of a structure that extends the delooping, for the reversed braiding, is that of any
chosen products. -/
theorem nonempty_equivalence_tensor
    (d : @DeloopingExtension k _ B _ _ _ _ (reverseBraiding B) _ _ _ M) :
    Nonempty (Bicategory.Equivalence P.tensor M.tensor) := by
  obtain ⟨H, i⟩ := d
  exact nonempty_equivalence_tensor_of_inclusion.{w, v, u} k P H i

/-- A monoidal structure whose product is that of chosen products extends the delooping, for the
reversed braiding. -/
theorem nonempty_deloopingExtension (e : Bicategory.Equivalence P.tensor M.tensor) :
    Nonempty (@DeloopingExtension k _ B _ _ _ _ (reverseBraiding B) _ _ _ M) := by
  obtain ⟨L, hL⟩ := exists_monoidalHomomorphism_of_tensor.{w, v, u} k P
    (M := P.monoidalBicategory) (Bicategory.Equivalence.id _) e
  let F := Suspension.inclusion k B
  have h : F = F.comp L.toPseudofunctor := by
    rw [hL]
    exact (Pseudofunctor.comp_id _).symm
  let H := FurtherNotions.compHomomorphism (Suspension.extension k B P) L
  let i : Bicategory.Equivalence (F.comp L.toPseudofunctor) F := h ▸ Bicategory.Equivalence.id F
  exact ⟨@DeloopingExtension.mk k _ B _ _ _ _ (reverseBraiding B) _ _ _ _ H i⟩

end FurtherTheory

end
